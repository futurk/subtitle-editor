import os
import sys
import re
import json
import copy
import time
import bisect
import locale
import functools
import hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
import shutil
import tempfile
import wave
import platform
import subprocess
import urllib.request
import urllib.error
import numpy as np
import pyqtgraph as pg

from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QPushButton, QFileDialog, QTableWidget, QTableWidgetItem,
    QHeaderView, QSplitter, QLabel, QMessageBox, QStackedWidget,
    QLineEdit, QTextEdit, QPlainTextEdit, QStyle, QSizePolicy,
    QAbstractItemView, QCheckBox, QFrame, QDialog, QSpinBox,
    QDialogButtonBox, QInputDialog, QMenu, QFormLayout, QComboBox,
    QProgressDialog, QProgressBar, QDoubleSpinBox, QGroupBox, QStyleFactory,
    QListWidget, QListWidgetItem, QRadioButton
)
from PyQt6.QtMultimedia import QMediaPlayer, QAudioOutput
from PyQt6.QtMultimediaWidgets import QVideoWidget
from PyQt6.QtOpenGLWidgets import QOpenGLWidget
from PyQt6.QtGui import QAction, QKeySequence, QColor, QBrush, QPalette, QOpenGLContext
from PyQt6.QtCore import (
    Qt, QUrl, QEvent, QSize, QPointF, QRectF, QObject, QThread, QTimer, QSettings,
    QCoreApplication, QLibraryInfo, QProcess, pyqtSignal
)

try:
    locale.setlocale(locale.LC_NUMERIC, "C")
except Exception:
    pass

try:
    import mpv  # type: ignore
    HAS_MPV = True
except (ImportError, OSError):
    mpv = None
    HAS_MPV = False

try:
    from babel import Locale as BabelLocale
    from babel.localedata import locale_identifiers as babel_locale_identifiers
    HAS_BABEL = True
except ImportError:
    BabelLocale = None
    babel_locale_identifiers = None
    HAS_BABEL = False


VIDEO_EXTENSIONS = {".mp4", ".mkv", ".mov", ".avi", ".webm"}
AUDIO_EXTENSIONS = {".mp3", ".wav", ".flac", ".ogg", ".m4a", ".aac", ".wma", ".opus"}
ALL_MEDIA_EXTENSIONS = VIDEO_EXTENSIONS | AUDIO_EXTENSIONS

VIDEO_EXPORT_FORMATS = {"mp4", "mkv", "webm"}
MIN_MEDIA_GAP_SEC = 0.02
SPEED_ENGINE_RUBBERBAND = "rubberband"
SPEED_ENGINE_ATEMPO = "atempo"
SPEED_PREVIEW_MAX_SOURCE_SEC = 4.0
EXPORT_CACHE_VERSION = 7
EXPORT_AUDIO_WORKERS = max(1, min(4, os.cpu_count() or 1))
EXPORT_CACHE_MAX_BYTES = 10 * 1024 * 1024 * 1024
EXPORT_CACHE_MAX_AGE_SEC = 14 * 24 * 60 * 60
DEFAULT_VIDEO_WIDTH = 1280
DEFAULT_VIDEO_HEIGHT = 720
DEFAULT_VIDEO_FPS = 30

DEFAULT_ROW_BG = QBrush()
DEFAULT_ROW_FG = QBrush()

@functools.lru_cache(maxsize=1)
def locale_presets() -> tuple[tuple[str, str], ...]:
    """Returns CLDR locales with a region or script, sorted by display name."""
    if not HAS_BABEL:
        return ()

    rows: dict[str, str] = {}
    for identifier in babel_locale_identifiers():
        try:
            parsed = BabelLocale.parse(identifier)
        except Exception:
            continue
        if parsed.language in ("und", "root") or parsed.variant:
            continue
        if not (parsed.territory or parsed.script):
            continue
        if parsed.territory == "ZZ":
            continue
        tag = str(parsed).replace("_", "-")
        display = parsed.get_display_name("en") or tag
        rows[tag] = display

    return tuple(sorted(rows.items(), key=lambda item: (item[1].lower(), item[0])))


def parse_locale_tag(code: str):
    if not HAS_BABEL:
        return None
    normalized = str(code or "").strip().replace("-", "_")
    if not normalized:
        return None
    try:
        return BabelLocale.parse(normalized)
    except Exception:
        return None


def is_proper_locale(code: str) -> bool:
    """A stored locale must identify a region or script, not only a language."""
    parsed = parse_locale_tag(code)
    if parsed is not None:
        return bool(
            parsed.language not in ("und", "root")
            and not parsed.variant
            and (parsed.territory or parsed.script)
        )
    match = re.fullmatch(
        r"[A-Za-z]{2,3}(?:-[A-Za-z]{4})?(?:-(?:[A-Za-z]{2}|[0-9]{3}))",
        str(code or "").strip(),
    )
    return bool(match)


def normalize_locale_tag(code: str) -> str:
    """Canonical BCP 47 tag for a proper locale, or an empty string."""
    if not is_proper_locale(code):
        return ""
    parsed = parse_locale_tag(code)
    if parsed is not None:
        return str(parsed).replace("_", "-")
    return str(code).strip()


def is_dark_theme() -> bool:
    app = QApplication.instance()
    if app is None:
        return False
    return app.palette().window().color().lightness() < 128


def get_theme_colors() -> dict:
    if is_dark_theme():
        return {
            "grid": "#44444a",
            "border": "#44444a",
            "header_bg": "#2b2b30",
            "header_fg": "#e4e4e7",
            "active_bg": QBrush(QColor("#4a3f1f")),
            "active_fg": QBrush(QColor("#ffecb3")),
            "merged_bg": QBrush(QColor("#1f3a29")),
            "merged_fg": QBrush(QColor("#c8e6c9")),
            "warning_bg": QBrush(QColor("#4d2a24")),
            "warning_fg": QBrush(QColor("#ffb4a2")),
            "muted_text": "#a1a1aa",
        }
    return {
        "grid": "#d4d4d8",
        "border": "#c4c4cc",
        "header_bg": "#f4f4f5",
        "header_fg": "#18181b",
        "active_bg": QBrush(QColor("#fff3cd")),
        "active_fg": QBrush(QColor("#111111")),
        "merged_bg": QBrush(QColor("#e8f5e9")),
        "merged_fg": QBrush(QColor("#111111")),
        "warning_bg": QBrush(QColor("#ffe3dc")),
        "warning_fg": QBrush(QColor("#8a2f1a")),
        "muted_text": "#555555",
    }


# --- TTS Backend Configuration ---

TTS_BACKEND_SYSTEM = "system"
TTS_BACKEND_PIPER = "piper"
PIPER_SPEED_DEFAULT = 1.0
PIPER_NOISE_SCALE_DEFAULT = 0.667
PIPER_NOISE_W_DEFAULT = 0.333
PIPER_SENTENCE_SILENCE_DEFAULT = 0.0


def normalize_locale_key(code: str) -> str:
    return str(code or "").strip().lower().replace("-", "_")


def default_piper_voices_dir() -> str:
    data_dir = os.environ.get("PIPER_DATA_DIR", "").strip()
    if data_dir:
        return os.path.join(os.path.abspath(os.path.expanduser(data_dir)), "voices")
    data_home = os.environ.get("XDG_DATA_HOME", "").strip() or os.path.expanduser("~/.local/share")
    return os.path.join(data_home, "piper-tts", "voices")


def find_piper_binary() -> str:
    try:
        saved = str(_app_settings().value("tts/piper_binary", "") or "").strip()
    except Exception:
        saved = ""
    candidates = [saved, os.environ.get("PIPER_BIN", "").strip()]
    candidates.extend([shutil.which("piper-tts"), shutil.which("piper")])
    candidates.extend(["/usr/bin/piper-tts", "/usr/local/bin/piper-tts", "/opt/homebrew/bin/piper"])
    for path in candidates:
        if path and os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return ""


def system_tts_available() -> bool:
    system = platform.system()
    if system == "Darwin":
        return bool(shutil.which("say"))
    if system == "Windows":
        return bool(shutil.which("powershell") or shutil.which("pwsh"))
    return bool(shutil.which("espeak-ng") or shutil.which("espeak"))


def find_system_voices() -> list[dict]:
    """Enumerates installed OS voices for the current platform."""
    system = platform.system()
    voices: list[dict] = []
    seen: set[tuple[str, str]] = set()

    def add(name: str, locale_code: str, label: str, gender: str = "", age: str = ""):
        name = name.strip()
        locale_code = locale_code.strip()
        if not name or not locale_code:
            return
        key = (name, locale_code.lower())
        if key in seen:
            return
        seen.add(key)
        voices.append({
            "name": name,
            "locale": locale_code,
            "label": label,
            "gender": gender,
            "age": age,
        })

    try:
        if system == "Darwin" and shutil.which("say"):
            out = subprocess.check_output(
                ["say", "-v", "?"], text=True, stderr=subprocess.DEVNULL
            )
            for line in out.splitlines():
                match = re.match(
                    r"^(.+?)\s+([a-zA-Z]{2,3}[_-][a-zA-Z0-9]+)\s+#", line
                )
                if match:
                    name = match.group(1).strip()
                    locale_code = match.group(2).strip()
                    add(name, locale_code, f"{name} ({locale_code})")
        elif system == "Windows":
            shell = shutil.which("powershell") or shutil.which("pwsh")
            ps_cmd = (
                "Add-Type -AssemblyName System.Speech; "
                "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
                "$s.GetInstalledVoices() | Where-Object {$_.Enabled} | ForEach-Object { "
                "$v = $_.VoiceInfo; Write-Output ($v.Name + '|' + $v.Culture.Name + '|' + "
                "$v.Gender.ToString() + '|' + $v.Age.ToString()) }"
            )
            if not shell:
                return []
            out = subprocess.check_output(
                [shell, "-NoProfile", "-Command", ps_cmd],
                text=True,
                stderr=subprocess.DEVNULL
            )
            for line in out.splitlines():
                parts = [part.strip() for part in line.split("|")]
                if len(parts) >= 2 and parts[0] and parts[1]:
                    name, culture = parts[0], parts[1]
                    gender = parts[2] if len(parts) > 2 else ""
                    age = parts[3] if len(parts) > 3 else ""
                    tags = [culture]
                    if gender:
                        tags.append(gender)
                    add(name, culture, f"{name} ({', '.join(tags)})", gender, age)
        else:
            espeak_bin = shutil.which("espeak-ng") or shutil.which("espeak")
            if espeak_bin:
                out = subprocess.check_output(
                    [espeak_bin, "--voices"], text=True, stderr=subprocess.DEVNULL
                )
                for line in out.splitlines()[1:]:
                    parts = line.split()
                    if len(parts) >= 4:
                        locale_code = parts[1]
                        voice_name = parts[3]
                        add(locale_code, locale_code, f"{voice_name} ({locale_code})")
    except Exception:
        pass

    voices.sort(key=lambda voice: (voice["locale"].lower(), voice["name"].lower()))
    return voices


def suggest_locale_mappings(voices: list[dict]) -> dict[str, str]:
    """Builds editable exact-locale suggestions from a voice list."""
    suggestions: dict[str, str] = {}
    for voice in voices:
        name = str(voice.get("name", "")).strip()
        locale_key = str(voice.get("locale", "")).strip()
        if not name or not is_proper_locale(locale_key):
            continue
        suggestions.setdefault(normalize_locale_key(locale_key), name)
    return suggestions


def resolve_mapped_voice(
    locale_code: str,
    mapping: dict[str, str],
    voice_names: set[str]
) -> str:
    key = normalize_locale_key(locale_code)
    if not key:
        return ""

    if key in mapping:
        voice = str(mapping.get(key, "")).strip()
        return voice if voice in voice_names else ""
    return ""


def _load_locale_map(settings: QSettings, key: str) -> dict[str, str]:
    raw = settings.value(key, "")
    if isinstance(raw, dict):
        data = raw
    elif isinstance(raw, str) and raw.strip():
        try:
            data = json.loads(raw)
        except ValueError:
            return {}
    else:
        return {}
    if not isinstance(data, dict):
        return {}
    result: dict[str, str] = {}
    for locale_key, voice in data.items():
        if not is_proper_locale(str(locale_key)):
            continue
        normalized = normalize_locale_key(str(locale_key))
        voice_name = str(voice or "").strip()
        if normalized and voice_name:
            result[normalized] = voice_name
    return result


def piper_model_info(model_path: str) -> dict:
    """Reads speaker/sample-rate metadata from a Piper .onnx.json file."""
    info = {
        "num_speakers": 1,
        "sample_rate": 0,
        "speaker_names": {},
    }
    json_path = model_path + ".json"
    try:
        with open(json_path, "r", encoding="utf-8") as handle:
            data = json.load(handle)
    except (OSError, ValueError):
        return info
    if not isinstance(data, dict):
        return info

    try:
        info["num_speakers"] = max(1, int(data.get("num_speakers") or 1))
    except (TypeError, ValueError):
        pass
    audio = data.get("audio")
    if isinstance(audio, dict):
        try:
            info["sample_rate"] = int(audio.get("sample_rate") or 0)
        except (TypeError, ValueError):
            pass

    speaker_map = data.get("speaker_id_map")
    if isinstance(speaker_map, dict):
        for name, speaker_id in speaker_map.items():
            try:
                info["speaker_names"][int(speaker_id)] = str(name)
            except (TypeError, ValueError):
                continue
    return info


def find_piper_voices(voices_dir: str) -> list[dict]:
    """Scans a directory for Piper .onnx models and returns display metadata."""
    directory = os.path.abspath(
        os.path.expanduser((voices_dir or "").strip() or default_piper_voices_dir())
    )
    if not os.path.isdir(directory):
        return []

    try:
        entries = sorted(os.listdir(directory))
    except OSError:
        return []

    voices: list[dict] = []
    seen: set[str] = set()
    for entry in entries:
        if not entry.lower().endswith(".onnx"):
            continue
        path = os.path.join(directory, entry)
        if not os.path.isfile(path):
            continue
        name = entry[:-5]
        if name in seen:
            continue
        seen.add(name)

        json_path = path + ".json"
        if not os.path.isfile(json_path):
            json_path = ""

        gender = ""
        try:
            with open(os.path.join(directory, name + ".gender"), "r", encoding="utf-8") as handle:
                candidate = handle.read().strip().lower()
            if candidate in ("male", "female", "neutral"):
                gender = candidate
        except OSError:
            pass

        parts = name.split("-")
        if len(parts) >= 3:
            locale_code = parts[0]
            quality = parts[-1]
            person = "-".join(parts[1:-1])
        else:
            locale_code = ""
            quality = ""
            person = name

        person_label = person.replace("_", " ").replace("-", " ").title()
        tags = [locale_code, quality, gender]
        label = person_label
        if any(tags):
            label = f"{person_label} ({', '.join(tag for tag in tags if tag)})"

        model_info = piper_model_info(path)
        voices.append({
            "name": name,
            "path": path,
            "json_path": json_path,
            "label": label,
            "locale": locale_code,
            "quality": quality,
            "gender": gender,
            "num_speakers": model_info["num_speakers"],
            "sample_rate": model_info["sample_rate"],
            "speaker_names": model_info["speaker_names"],
        })

    voices.sort(key=lambda voice: (voice["locale"].lower(), voice["name"].lower()))
    return voices


def tts_settings_snapshot() -> dict:
    settings = _app_settings()

    piper_binary = (
        str(settings.value("tts/piper_binary", "") or "").strip()
        or find_piper_binary()
    )
    voices_dir = (
        str(settings.value("tts/piper_voices_dir", "") or "").strip()
        or default_piper_voices_dir()
    )

    saved_backend = str(settings.value("tts/backend", "") or "").strip().lower()
    if saved_backend not in (TTS_BACKEND_SYSTEM, TTS_BACKEND_PIPER):
        saved_backend = (
            TTS_BACKEND_SYSTEM if system_tts_available() else TTS_BACKEND_PIPER
        )
        if saved_backend == TTS_BACKEND_PIPER and not piper_binary:
            saved_backend = TTS_BACKEND_SYSTEM

    def read_float(key: str, default: float, minimum: float, maximum: float) -> float:
        try:
            value = float(settings.value(key, default))
        except (TypeError, ValueError):
            value = default
        return min(maximum, max(minimum, value))

    def read_int(key: str, default: int, minimum: int, maximum: int) -> int:
        try:
            value = int(settings.value(key, default))
        except (TypeError, ValueError):
            value = default
        return min(maximum, max(minimum, value))

    return {
        "backend": saved_backend,
        "piper_binary": piper_binary,
        "piper_voices_dir": voices_dir,
        "piper_speed": read_float("tts/piper_speed", PIPER_SPEED_DEFAULT, 0.25, 4.0),
        "piper_speaker": read_int("tts/piper_speaker", 0, 0, 999),
        "piper_noise_scale": read_float(
            "tts/piper_noise_scale", PIPER_NOISE_SCALE_DEFAULT, 0.0, 1.0
        ),
        "piper_noise_w": read_float("tts/piper_noise_w", PIPER_NOISE_W_DEFAULT, 0.0, 1.0),
        "piper_sentence_silence": read_float(
            "tts/piper_sentence_silence", PIPER_SENTENCE_SILENCE_DEFAULT, 0.0, 10.0
        ),
        "system_locale_map": _load_locale_map(settings, "tts/system_locale_map"),
        "piper_locale_map": _load_locale_map(settings, "tts/piper_locale_map"),
    }


def save_tts_settings(config: dict):
    settings = _app_settings()
    settings.setValue("tts/backend", config.get("backend", TTS_BACKEND_SYSTEM))
    settings.setValue("tts/piper_binary", config.get("piper_binary", ""))
    settings.setValue("tts/piper_voices_dir", config.get("piper_voices_dir", ""))
    settings.setValue("tts/piper_speed", config.get("piper_speed", PIPER_SPEED_DEFAULT))
    settings.setValue("tts/piper_speaker", config.get("piper_speaker", 0))
    settings.setValue(
        "tts/piper_noise_scale", config.get("piper_noise_scale", PIPER_NOISE_SCALE_DEFAULT)
    )
    settings.setValue("tts/piper_noise_w", config.get("piper_noise_w", PIPER_NOISE_W_DEFAULT))
    settings.setValue(
        "tts/piper_sentence_silence",
        config.get("piper_sentence_silence", PIPER_SENTENCE_SILENCE_DEFAULT),
    )
    settings.setValue(
        "tts/system_locale_map",
        json.dumps(config.get("system_locale_map", {}), ensure_ascii=False, sort_keys=True)
    )
    settings.setValue(
        "tts/piper_locale_map",
        json.dumps(config.get("piper_locale_map", {}), ensure_ascii=False, sort_keys=True)
    )
    settings.remove("tts/piper_voice")
    settings.remove("tts/system_voice")
    settings.sync()


# --- Offline OS TTS Engine ---

class OfflineTTSEngine:
    """Offline TTS wrapper supporting Piper and macOS/Windows/Linux system engines."""

    @staticmethod
    def list_voices(config: dict | None = None) -> list[tuple[str, str]]:
        """Returns list of (voice_id, display_label) for the configured TTS backend."""
        config = config or tts_settings_snapshot()
        if config.get("backend") == TTS_BACKEND_PIPER:
            return [
                (voice["name"], voice["label"])
                for voice in find_piper_voices(config.get("piper_voices_dir", ""))
            ]

        return [
            (voice["name"], voice["label"])
            for voice in find_system_voices()
        ]

    @classmethod
    def _resolve_piper_voice(
        cls,
        locale_code: str,
        voice_id: str,
        config: dict
    ) -> tuple[str, str, str, int]:
        binary = str(config.get("piper_binary") or "").strip() or find_piper_binary()
        if binary and not os.path.isfile(binary):
            binary = shutil.which(binary) or binary
        if not binary or not os.path.isfile(binary):
            raise RuntimeError(
                "Piper TTS binary not found.\n\n"
                "Install 'piper-tts' or set its path in Settings > TTS."
            )

        voices = find_piper_voices(config.get("piper_voices_dir", ""))
        voice_names = {item["name"] for item in voices}

        chosen = voice_id.strip()
        if chosen in ("", "__mapped__"):
            mapping = config.get("piper_locale_map") or {}
            chosen = resolve_mapped_voice(locale_code, mapping, voice_names)
            if not chosen:
                raise RuntimeError(
                    f"No Piper voice mapped for locale {locale_code or '(unset)'}.\n\n"
                    "Add a locale-to-voice mapping in Settings > TTS."
                )

        voice = next((item for item in voices if item["name"] == chosen), None)
        if voice is not None:
            model_path = voice["path"]
            json_path = voice["json_path"]
            max_speaker = max(0, int(voice.get("num_speakers", 1)) - 1)
        else:
            model_path = os.path.abspath(os.path.expanduser(chosen))
            if not os.path.isfile(model_path) or not model_path.lower().endswith(".onnx"):
                raise RuntimeError(
                    f"Piper voice model not found: {chosen}\n\n"
                    "Check the voice folder in Settings > TTS."
                )
            json_path = model_path + ".json"
            if not os.path.isfile(json_path):
                json_path = ""
            max_speaker = max(
                0, int(piper_model_info(model_path)["num_speakers"]) - 1
            )

        return binary, model_path, json_path, max_speaker

    @staticmethod
    def _piper_synthesis_options(config: dict, max_speaker: int) -> list[str]:
        options: list[str] = []

        speed = float(config.get("piper_speed", PIPER_SPEED_DEFAULT) or PIPER_SPEED_DEFAULT)
        speed = min(4.0, max(0.25, speed))
        length_scale = 1.0 / speed
        if abs(length_scale - 1.0) > 1e-6:
            options.extend(["--length-scale", f"{length_scale:.3f}"])

        speaker = int(config.get("piper_speaker", 0) or 0)
        speaker = min(speaker, max_speaker)
        if speaker > 0:
            options.extend(["--speaker", str(speaker)])

        options.extend([
            "--noise-scale",
            f"{float(config.get('piper_noise_scale', PIPER_NOISE_SCALE_DEFAULT)):.3f}",
            "--noise-w-scale",
            f"{float(config.get('piper_noise_w', PIPER_NOISE_W_DEFAULT)):.3f}",
            "--sentence-silence",
            f"{float(config.get('piper_sentence_silence', PIPER_SENTENCE_SILENCE_DEFAULT)):.3f}",
        ])
        return options

    @classmethod
    def _synthesize_with_piper(
        cls,
        clean_text: str,
        raw_wav_path: str,
        locale_code: str,
        voice_id: str,
        config: dict
    ):
        binary, model_path, json_path, max_speaker = cls._resolve_piper_voice(
            locale_code, voice_id, config
        )

        cmd = [binary, "-m", model_path, "-f", raw_wav_path]
        if json_path and os.path.isfile(json_path):
            cmd.extend(["-c", json_path])
        cmd.extend(cls._piper_synthesis_options(config, max_speaker))

        try:
            result = subprocess.run(
                cmd,
                input=clean_text + "\n",
                text=True,
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE
            )
        except subprocess.CalledProcessError as exc:
            details = [
                line for line in (exc.stderr or "").strip().splitlines() if line.strip()
            ]
            detail = "\n".join(details[-5:]) or f"Exit code {exc.returncode}"
            raise RuntimeError(f"Piper TTS failed:\n\n{detail}") from exc
        except OSError as exc:
            raise RuntimeError(f"Could not start Piper TTS:\n\n{exc}") from exc

        if not os.path.isfile(raw_wav_path) or os.path.getsize(raw_wav_path) == 0:
            raise RuntimeError("Piper TTS produced no audio output.")

    @classmethod
    def synthesize_many_to_wav(
        cls,
        texts: list[str],
        out_dir: str,
        locale_code: str = "",
        voice_id: str = "",
        config: dict | None = None,
        normalize: bool = True,
        progress_callback=None
    ) -> list[str]:
        """Synthesizes one WAV per text, loading the Piper model only once when possible."""
        config = config or tts_settings_snapshot()
        clean_texts = [
            re.sub(r"\s+", " ", str(text)).strip()
            for text in texts
        ]
        clean_texts = [text for text in clean_texts if text]
        if not clean_texts:
            return []

        os.makedirs(out_dir, exist_ok=True)
        total = len(clean_texts)

        if config.get("backend") != TTS_BACKEND_PIPER:
            paths: list[str] = []
            for idx, text in enumerate(clean_texts, start=1):
                out_path = os.path.join(out_dir, f"tts_{idx:05d}.wav")
                cls.synthesize_to_wav(
                    text, out_path, locale_code=locale_code,
                    voice_id=voice_id, config=config, normalize=normalize
                )
                paths.append(out_path)
                if progress_callback:
                    progress_callback(idx, total)
            return paths

        binary, model_path, json_path, max_speaker = cls._resolve_piper_voice(
            locale_code, voice_id, config
        )
        input_path = os.path.join(out_dir, "piper_input.txt")
        with open(input_path, "w", encoding="utf-8") as handle:
            for text in clean_texts:
                handle.write(text + "\n")

        cmd = [binary, "-m", model_path]
        if json_path and os.path.isfile(json_path):
            cmd.extend(["-c", json_path])
        cmd.extend([
            "-i", input_path,
            "-d", out_dir,
            "--output-dir-naming", "timestamp",
        ])
        cmd.extend(cls._piper_synthesis_options(config, max_speaker))

        written_paths: list[str] = []
        stderr_tail: list[str] = []
        try:
            proc = subprocess.Popen(
                cmd,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                text=True
            )
        except OSError as exc:
            raise RuntimeError(f"Could not start Piper TTS:\n\n{exc}") from exc

        try:
            assert proc.stderr is not None
            for raw_line in proc.stderr:
                line = raw_line.strip()
                if not line:
                    continue
                stderr_tail.append(line)
                if len(stderr_tail) > 40:
                    stderr_tail.pop(0)
                if "Wrote " in line:
                    candidate = line.split("Wrote ", 1)[1].strip()
                    if candidate:
                        written_paths.append(candidate)
                    if progress_callback:
                        progress_callback(min(len(written_paths), total), total)
            return_code = proc.wait()
        finally:
            if proc.stderr is not None:
                try:
                    proc.stderr.close()
                except OSError:
                    pass

        if return_code != 0:
            detail = "\n".join(stderr_tail[-8:]) or f"Exit code {return_code}"
            raise RuntimeError(f"Batch Piper TTS failed:\n\n{detail}")

        if (
            len(written_paths) == total
            and all(os.path.isfile(path) for path in written_paths)
        ):
            return written_paths

        files = [
            os.path.join(out_dir, name)
            for name in os.listdir(out_dir)
            if name.lower().endswith(".wav")
        ]

        def sort_key(file_path: str):
            stem = os.path.splitext(os.path.basename(file_path))[0]
            try:
                order = int(stem)
            except ValueError:
                order = 0
            try:
                mtime = os.stat(file_path).st_mtime_ns
            except OSError:
                mtime = 0
            return (order, mtime, file_path)

        files.sort(key=sort_key)
        if len(files) != total:
            raise RuntimeError(
                f"Piper produced {len(files)} audio file(s) for {total} line(s).\n\n"
                "Try exporting again, or use a single line to isolate the problem."
            )

        if progress_callback:
            progress_callback(total, total)
        return files

    @classmethod
    def synthesize_to_wav(
        cls,
        text: str,
        out_wav_path: str,
        locale_code: str = "",
        voice_id: str = "",
        config: dict | None = None,
        normalize: bool = True
    ):
        """Synthesizes `text` offline and writes a WAV file.

        When normalize is False, the engine-native WAV is written directly and the
        caller is responsible for resampling/channel conversion.
        """
        clean_text = re.sub(r"\s+", " ", text).strip()
        if not clean_text:
            raise ValueError("Empty text passed to TTS.")

        config = config or tts_settings_snapshot()
        use_piper = config.get("backend") == TTS_BACKEND_PIPER

        system = platform.system()
        chosen_voice = voice_id.strip()
        if not use_piper:
            voices = find_system_voices()
            voice_names = {item["name"] for item in voices}
            if chosen_voice in ("", "__mapped__"):
                mapping = config.get("system_locale_map") or {}
                chosen_voice = resolve_mapped_voice(
                    locale_code, mapping, voice_names
                )
                if not chosen_voice:
                    raise RuntimeError(
                        f"No system voice mapped for locale {locale_code or '(unset)'}.\n\n"
                        "Add a locale-to-voice mapping in Settings > TTS."
                    )
            elif chosen_voice not in voice_names:
                raise RuntimeError(
                    f"System voice not found: {chosen_voice}\n\n"
                    "Refresh the voice list in Settings > TTS."
                )

        raw_temp = out_wav_path + ".raw_tts.wav"

        try:
            if use_piper:
                cls._synthesize_with_piper(
                    clean_text, raw_temp, locale_code, voice_id, config
                )
            elif system == "Darwin":
                if not shutil.which("say"):
                    raise RuntimeError("macOS 'say' command not found.")
                cmd = ["say", "-o", raw_temp, "--data-format=LEI16@22050"]
                cmd.extend(["-v", chosen_voice])
                cmd.append(clean_text)
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)

            elif system == "Windows":
                shell = shutil.which("powershell") or shutil.which("pwsh")
                if not shell:
                    raise RuntimeError("PowerShell is required for Windows TTS.")
                ps_script = (
                    "Add-Type -AssemblyName System.Speech; "
                    "$s = New-Object System.Speech.Synthesis.SpeechSynthesizer; "
                    "$s.SelectVoice($env:TTS_VOICE); "
                    "$s.SetOutputToWaveFile($env:TTS_OUT); "
                    "$s.Speak($env:TTS_TEXT); "
                    "$s.Dispose();"
                )
                env = os.environ.copy()
                env["TTS_VOICE"] = chosen_voice
                env["TTS_OUT"] = raw_temp
                env["TTS_TEXT"] = clean_text
                subprocess.run(
                    [shell, "-NoProfile", "-Command", ps_script],
                    check=True,
                    env=env,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.PIPE
                )
            else:
                espeak_bin = shutil.which("espeak-ng") or shutil.which("espeak")
                if not espeak_bin:
                    raise RuntimeError(
                        "No system TTS engine found.\n\n"
                        "Install 'espeak-ng' (or 'espeak'), or select Piper in Settings > TTS."
                    )
                cmd = [espeak_bin, "-w", raw_temp, "-v", chosen_voice]
                cmd.append(clean_text)
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)

            norm_cmd = [
                "ffmpeg", "-y", "-v", "error",
                "-i", raw_temp,
                "-ar", "44100",
                "-ac", "2",
                "-c:a", "pcm_s16le",
                out_wav_path
            ]
            if normalize:
                subprocess.run(norm_cmd, check=True)
            else:
                os.replace(raw_temp, out_wav_path)
        finally:
            if os.path.exists(raw_temp):
                try:
                    os.remove(raw_temp)
                except OSError:
                    pass


# --- Local whisper.cpp Speech-to-Text ---

WHISPER_MODEL_REPO_URL = "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-{name}.bin"
WHISPER_MODEL_CHOICES: list[tuple[str, str, int]] = [
    ("tiny", "Tiny (75 MB)", 75_000_000),
    ("base", "Base (142 MB)", 142_000_000),
    ("small", "Small (466 MB)", 466_000_000),
    ("medium", "Medium (1.5 GB)", 1_500_000_000),
    ("large-v3-turbo", "Large v3 Turbo (1.6 GB) — recommended", 1_550_000_000),
    ("large-v3", "Large v3 (3.1 GB)", 3_100_000_000),
]
APP_SETTINGS_ORG = "SubtitleEditor"
APP_SETTINGS_APP = "SubtitleEditor"


def _app_settings() -> QSettings:
    return QSettings(APP_SETTINGS_ORG, APP_SETTINGS_APP)


# --- Appearance / System Theme ---

APPEARANCE_AUTO = "auto"
APPEARANCE_DARK = "dark"
APPEARANCE_LIGHT = "light"
_AUTO_DARK_CACHE: bool | None = None
_AUTO_DARK_CACHE_LOADED = False
_ORIGINAL_STYLE_NAME: str | None = None
_ORIGINAL_PALETTE: QPalette | None = None


def load_appearance_preference() -> str:
    try:
        value = str(_app_settings().value("appearance/theme", APPEARANCE_AUTO) or "")
    except Exception:
        value = APPEARANCE_AUTO
    value = value.strip().lower()
    return value if value in (APPEARANCE_AUTO, APPEARANCE_DARK, APPEARANCE_LIGHT) else APPEARANCE_AUTO


def save_appearance_preference(preference: str):
    preference = preference.strip().lower()
    if preference not in (APPEARANCE_AUTO, APPEARANCE_DARK, APPEARANCE_LIGHT):
        preference = APPEARANCE_AUTO
    settings = _app_settings()
    settings.setValue("appearance/theme", preference)
    settings.sync()


def _bundled_qt_version() -> tuple[int, int, int] | None:
    try:
        version = QLibraryInfo.version()
        return (
            int(version.majorVersion()),
            int(version.minorVersion()),
            int(version.microVersion()),
        )
    except Exception:
        return None


def _system_qt_version() -> tuple[int, int, int] | None:
    candidates = [
        "/usr/lib/libQt6Core.so.6",
        "/usr/lib64/libQt6Core.so.6",
        "/usr/local/lib/libQt6Core.so.6",
        "/usr/lib/x86_64-linux-gnu/libQt6Core.so.6",
        "/usr/lib/aarch64-linux-gnu/libQt6Core.so.6",
    ]
    for path in candidates:
        if not os.path.exists(path):
            continue
        real_path = os.path.realpath(path)
        match = re.search(
            r"libQt6Core\.so\.(\d+)\.(\d+)(?:\.(\d+))?",
            os.path.basename(real_path)
        )
        if match:
            return (
                int(match.group(1)),
                int(match.group(2)),
                int(match.group(3) or 0),
            )
    return None


def _system_qt_plugin_dirs() -> list[str]:
    candidates = [
        "/usr/lib/qt6/plugins",
        "/usr/lib64/qt6/plugins",
        "/usr/lib/x86_64-linux-gnu/qt6/plugins",
        "/usr/lib/aarch64-linux-gnu/qt6/plugins",
        "/usr/local/lib/qt6/plugins",
    ]
    result: list[str] = []
    for path in candidates:
        if not os.path.isdir(path):
            continue
        if (
            os.path.isdir(os.path.join(path, "platformthemes"))
            or os.path.isdir(os.path.join(path, "styles"))
        ):
            result.append(path)
    return result


def configure_qt_plugin_paths():
    """Expose system Qt theme/style plugins to a wheel-bundled PyQt6."""
    theme = os.environ.get("QT_QPA_PLATFORMTHEME", "").strip()
    style_override = os.environ.get("QT_STYLE_OVERRIDE", "").strip()
    if not theme and not style_override:
        return
    system_dirs = _system_qt_plugin_dirs()
    if not system_dirs:
        return
    bundled_version = _bundled_qt_version()
    system_version = _system_qt_version()
    if (
        bundled_version is not None
        and system_version is not None
        and bundled_version[:2] != system_version[:2]
    ):
        print(
            "Warning: system Qt "
            f"{system_version[0]}.{system_version[1]} does not match "
            f"bundled Qt {bundled_version[0]}.{bundled_version[1]}; "
            "system Qt theme/style plugins are disabled.",
            file=sys.stderr,
        )
        return
    try:
        bundled_dir = QLibraryInfo.path(
            QLibraryInfo.LibraryPath.PluginsPath
        )
    except Exception:
        bundled_dir = ""
    existing = os.environ.get("QT_PLUGIN_PATH", "")
    paths: list[str] = []
    seen: set[str] = set()
    for entry in [bundled_dir, *existing.split(os.pathsep), *system_dirs]:
        entry = str(entry).strip()
        if not entry:
            continue
        key = (
            os.path.realpath(entry)
            if os.path.exists(entry)
            else entry
        )
        if key in seen:
            continue
        seen.add(key)
        paths.append(entry)
    if paths:
        os.environ["QT_PLUGIN_PATH"] = os.pathsep.join(paths)


def _platform_theme_plugin_available() -> bool:
    theme = os.environ.get("QT_QPA_PLATFORMTHEME", "").strip()
    if not theme or theme.lower() == "generic":
        return False
    candidates = {f"lib{theme}.so", f"libq{theme}.so"}
    if theme in ("qt6ct", "qt5ct"):
        candidates.add("libqt6ct.so")
    try:
        library_paths = QCoreApplication.libraryPaths()
    except Exception:
        return False
    for base in library_paths:
        if not base:
            continue
        theme_dir = os.path.join(base, "platformthemes")
        for name in candidates:
            if os.path.isfile(os.path.join(theme_dir, name)):
                return True
    return False


def clear_auto_theme_cache():
    global _AUTO_DARK_CACHE, _AUTO_DARK_CACHE_LOADED
    _AUTO_DARK_CACHE = None
    _AUTO_DARK_CACHE_LOADED = False


def _gnome_family_desktop() -> bool:
    desktop = os.environ.get("XDG_CURRENT_DESKTOP", "").lower()
    return any(
        name in desktop
        for name in ("gnome", "unity", "cinnamon", "mate", "budgie", "pantheon")
    )


def _desktop_dark_state() -> bool | None:
    global _AUTO_DARK_CACHE, _AUTO_DARK_CACHE_LOADED
    if _AUTO_DARK_CACHE_LOADED:
        return _AUTO_DARK_CACHE

    state: bool | None = None

    gtk_theme = os.environ.get("GTK_THEME", "").strip().lower()
    if gtk_theme:
        state = "dark" in gtk_theme

    if state is None and _gnome_family_desktop():
        try:
            result = subprocess.run(
                [
                    "gsettings", "get",
                    "org.gnome.desktop.interface", "color-scheme",
                ],
                check=False,
                capture_output=True,
                text=True,
                timeout=2,
            )
            if result.returncode == 0:
                value = (result.stdout or "").strip().lower()
                if "prefer-dark" in value or value.endswith("dark'"):
                    state = True
                elif "prefer-light" in value or value.endswith("light'"):
                    state = False
        except (OSError, subprocess.SubprocessError):
            pass

        if state is None:
            try:
                result = subprocess.run(
                    [
                        "gsettings", "get",
                        "org.gnome.desktop.interface", "gtk-theme",
                    ],
                    check=False,
                    capture_output=True,
                    text=True,
                    timeout=2,
                )
                if result.returncode == 0:
                    gtk_value = (result.stdout or "").strip().lower()
                    if gtk_value:
                        state = "dark" in gtk_value
            except (OSError, subprocess.SubprocessError):
                pass

    _AUTO_DARK_CACHE = state
    _AUTO_DARK_CACHE_LOADED = True
    return state


def _desktop_prefers_dark() -> bool:
    return bool(_desktop_dark_state())


def _detect_system_scheme(app: QApplication) -> bool | None:
    scheme = app.styleHints().colorScheme()
    if scheme == Qt.ColorScheme.Dark:
        return True
    desktop_state = _desktop_dark_state()
    if desktop_state is not None:
        return desktop_state
    if scheme == Qt.ColorScheme.Light:
        return False
    return None


def detect_system_dark(app: QApplication) -> bool:
    return bool(_detect_system_scheme(app))


def _build_dark_palette() -> QPalette:
    palette = QPalette()
    colors = {
        QPalette.ColorRole.Window: "#2b2b2b",
        QPalette.ColorRole.WindowText: "#e4e4e7",
        QPalette.ColorRole.Base: "#1e1e1e",
        QPalette.ColorRole.AlternateBase: "#252525",
        QPalette.ColorRole.ToolTipBase: "#2b2b30",
        QPalette.ColorRole.ToolTipText: "#e4e4e7",
        QPalette.ColorRole.Text: "#e4e4e7",
        QPalette.ColorRole.Button: "#353535",
        QPalette.ColorRole.ButtonText: "#e4e4e7",
        QPalette.ColorRole.BrightText: "#ff6b6b",
        QPalette.ColorRole.Highlight: "#4a90d9",
        QPalette.ColorRole.HighlightedText: "#ffffff",
        QPalette.ColorRole.Link: "#64b5f6",
        QPalette.ColorRole.LinkVisited: "#ba68c8",
        QPalette.ColorRole.PlaceholderText: "#a1a1aa",
        QPalette.ColorRole.Light: "#4a4a4a",
        QPalette.ColorRole.Midlight: "#404040",
        QPalette.ColorRole.Dark: "#1b1b1b",
        QPalette.ColorRole.Mid: "#2f2f2f",
        QPalette.ColorRole.Shadow: "#121212",
    }
    for role, color in colors.items():
        palette.setColor(role, QColor(color))
    for role in (
        QPalette.ColorRole.WindowText,
        QPalette.ColorRole.Text,
        QPalette.ColorRole.ButtonText,
    ):
        palette.setColor(QPalette.ColorGroup.Disabled, role, QColor("#7a7a7a"))
    palette.setColor(
        QPalette.ColorGroup.Disabled,
        QPalette.ColorRole.Highlight,
        QColor("#3a3a3a"),
    )
    palette.setColor(
        QPalette.ColorGroup.Disabled,
        QPalette.ColorRole.HighlightedText,
        QColor("#8a8a8a"),
    )
    return palette


def _build_light_palette() -> QPalette:
    palette = QPalette()
    colors = {
        QPalette.ColorRole.Window: "#faf9f8",
        QPalette.ColorRole.WindowText: "#111111",
        QPalette.ColorRole.Base: "#ffffff",
        QPalette.ColorRole.AlternateBase: "#f4f4f5",
        QPalette.ColorRole.ToolTipBase: "#ffffdc",
        QPalette.ColorRole.ToolTipText: "#111111",
        QPalette.ColorRole.Text: "#111111",
        QPalette.ColorRole.Button: "#f0f0f0",
        QPalette.ColorRole.ButtonText: "#111111",
        QPalette.ColorRole.BrightText: "#cc0000",
        QPalette.ColorRole.Highlight: "#0078d4",
        QPalette.ColorRole.HighlightedText: "#ffffff",
        QPalette.ColorRole.Link: "#0066cc",
        QPalette.ColorRole.LinkVisited: "#7b1fa2",
        QPalette.ColorRole.PlaceholderText: "#777777",
        QPalette.ColorRole.Light: "#ffffff",
        QPalette.ColorRole.Midlight: "#e8e8e8",
        QPalette.ColorRole.Dark: "#c0c0c0",
        QPalette.ColorRole.Mid: "#b0b0b0",
        QPalette.ColorRole.Shadow: "#808080",
    }
    for role, color in colors.items():
        palette.setColor(role, QColor(color))
    for role in (
        QPalette.ColorRole.WindowText,
        QPalette.ColorRole.Text,
        QPalette.ColorRole.ButtonText,
    ):
        palette.setColor(QPalette.ColorGroup.Disabled, role, QColor("#a0a0a0"))
    palette.setColor(
        QPalette.ColorGroup.Disabled,
        QPalette.ColorRole.Highlight,
        QColor("#d0d0d0"),
    )
    palette.setColor(
        QPalette.ColorGroup.Disabled,
        QPalette.ColorRole.HighlightedText,
        QColor("#808080"),
    )
    return palette


def _qt6ct_configured_style() -> str:
    xdg_config = os.environ.get("XDG_CONFIG_HOME", "").strip()
    base = xdg_config if xdg_config else os.path.expanduser("~/.config")
    path = os.path.join(base, "qt6ct", "qt6ct.conf")
    if not os.path.isfile(path):
        return ""
    try:
        settings = QSettings(path, QSettings.Format.IniFormat)
        value = settings.value("Appearance/style", "")
        return str(value or "").strip()
    except Exception:
        return ""


def _original_style_is_adwaita(style_name: str) -> bool:
    lowered = str(style_name or "").strip().lower()
    if "adwaita" in lowered:
        return True
    theme = os.environ.get("QT_QPA_PLATFORMTHEME", "").strip().lower()
    if "qt6ct" in lowered or theme in ("qt6ct", "qt5ct"):
        return _qt6ct_configured_style().lower().startswith("adwaita")
    return False


def _style_palette(style_name: str) -> QPalette | None:
    try:
        style = QStyleFactory.create(style_name)
        if style is not None:
            return style.standardPalette()
    except Exception:
        pass
    return None


def _capture_original_appearance(app: QApplication):
    global _ORIGINAL_STYLE_NAME, _ORIGINAL_PALETTE
    if _ORIGINAL_STYLE_NAME is not None:
        return
    _ORIGINAL_STYLE_NAME = app.style().objectName()
    _ORIGINAL_PALETTE = QPalette(app.palette())


def _palette_matches(current: QPalette, target: QPalette) -> bool:
    roles = (
        QPalette.ColorRole.Window,
        QPalette.ColorRole.WindowText,
        QPalette.ColorRole.Base,
        QPalette.ColorRole.AlternateBase,
        QPalette.ColorRole.Text,
        QPalette.ColorRole.Button,
        QPalette.ColorRole.ButtonText,
        QPalette.ColorRole.Highlight,
        QPalette.ColorRole.HighlightedText,
        QPalette.ColorRole.ToolTipBase,
        QPalette.ColorRole.ToolTipText,
        QPalette.ColorRole.Link,
    )
    for role in roles:
        if current.color(role) != target.color(role):
            return False
    return True


def _resolve_appearance(
    app: QApplication,
    desired_dark: bool
) -> tuple[str, QPalette]:
    _capture_original_appearance(app)
    orig_style = _ORIGINAL_STYLE_NAME or app.style().objectName()
    orig_palette = _ORIGINAL_PALETTE or QPalette(app.palette())
    orig_dark = orig_palette.window().color().lightness() < 128
    style_keys = set(QStyleFactory.keys())
    adwaita_like = _original_style_is_adwaita(orig_style)

    if desired_dark:
        if adwaita_like and "Adwaita-Dark" in style_keys:
            palette = _style_palette("Adwaita-Dark")
            if (
                palette is not None
                and palette.window().color().lightness() < 128
            ):
                return "Adwaita-Dark", palette
        if orig_dark:
            return orig_style, orig_palette
        return orig_style, _build_dark_palette()

    current_dark = app.palette().window().color().lightness() < 128
    if adwaita_like and not orig_dark:
        return orig_style, orig_palette
    if orig_dark:
        if adwaita_like and "Adwaita" in style_keys:
            palette = _style_palette("Adwaita")
            if (
                palette is not None
                and palette.window().color().lightness() >= 128
            ):
                return "Adwaita", palette
        return orig_style, _build_light_palette()
    if current_dark:
        return orig_style, _build_light_palette()
    return orig_style, orig_palette


def apply_appearance(
    app: QApplication,
    preference: str | None = None,
    refresh_detection: bool = False
) -> bool:
    """Applies the effective appearance palette. Returns True when dark."""
    if preference is None:
        preference = load_appearance_preference()
    if refresh_detection:
        clear_auto_theme_cache()
    _capture_original_appearance(app)

    if preference == APPEARANCE_DARK:
        effective_dark = True
    elif preference == APPEARANCE_LIGHT:
        effective_dark = False
    else:
        system_scheme = _detect_system_scheme(app)
        if system_scheme is None and _platform_theme_plugin_available():
            return app.palette().window().color().lightness() < 128
        effective_dark = bool(system_scheme)

    target_style, target_palette = _resolve_appearance(app, effective_dark)
    style_changed = (
        app.style().objectName().lower() != target_style.lower()
    )
    if style_changed:
        try:
            app.setStyle(target_style)
        except Exception:
            style_changed = False
    if style_changed or not _palette_matches(app.palette(), target_palette):
        app.setPalette(target_palette)
    return effective_dark


def _whisper_models_dir() -> str:
    data_home = os.environ.get("XDG_DATA_HOME", "").strip() or os.path.expanduser("~/.local/share")
    return os.path.join(data_home, "whisper.cpp", "models")


def find_whisper_binary() -> str:
    """Locates a whisper.cpp CLI binary, preferring the saved setting and PATH."""
    candidates: list[str] = []

    try:
        saved = str(_app_settings().value("whisper/binary", "") or "").strip()
    except Exception:
        saved = ""
    if saved:
        candidates.append(saved)

    env_bin = os.environ.get("WHISPER_CPP_BIN", "").strip()
    if env_bin:
        candidates.append(env_bin)

    for name in ("whisper-cli", "whisper-cpp", "whisper"):
        found = shutil.which(name)
        if found:
            candidates.append(found)

    home = os.path.expanduser("~")
    candidates.extend([
        os.path.join(home, "whisper.cpp", "build", "bin", "whisper-cli"),
        os.path.join(home, "whisper.cpp", "build", "bin", "main"),
        "/usr/local/bin/whisper-cli",
        "/usr/bin/whisper-cli",
        "/opt/homebrew/bin/whisper-cli",
        "/opt/whisper.cpp/build/bin/whisper-cli",
    ])

    for path in candidates:
        if path and os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return ""


def whisper_binary_version(binary: str) -> str:
    if not binary or not os.path.isfile(binary):
        return ""
    try:
        result = subprocess.run(
            [binary, "--version"],
            check=False,
            capture_output=True,
            text=True,
            timeout=10
        )
    except (OSError, subprocess.SubprocessError):
        return ""

    combined = f"{result.stdout or ''}\n{result.stderr or ''}"
    for line in combined.splitlines():
        if line.strip():
            return line.strip()
    return ""


def find_whisper_models() -> list[str]:
    """Returns known ggml model files, sorted from smallest to largest."""
    seen: set[str] = set()
    models: list[str] = []

    def add(path: str):
        if not path:
            return
        path = os.path.abspath(os.path.expanduser(path))
        if path in seen:
            return
        if os.path.isfile(path) and path.lower().endswith(".bin"):
            seen.add(path)
            models.append(path)

    try:
        add(str(_app_settings().value("whisper/model", "") or "").strip())
    except Exception:
        pass
    add(os.environ.get("WHISPER_MODEL", "").strip())

    home = os.path.expanduser("~")
    search_dirs = [
        _whisper_models_dir(),
        os.path.join(os.environ.get("XDG_CACHE_HOME", "").strip() or os.path.join(home, ".cache"),
                     "whisper.cpp", "models"),
        os.path.join(home, "whisper.cpp", "models"),
        os.path.join(home, "whisper.cpp"),
        "/usr/share/whisper.cpp/models",
        "/usr/local/share/whisper.cpp/models",
    ]
    for directory in search_dirs:
        if not directory or not os.path.isdir(directory):
            continue
        try:
            for entry in sorted(os.listdir(directory)):
                if entry.lower().startswith("ggml-") and entry.lower().endswith(".bin"):
                    add(os.path.join(directory, entry))
        except OSError:
            continue

    def sort_key(path: str):
        name = os.path.basename(path).lower()
        for idx, (slug, _label, _size) in enumerate(WHISPER_MODEL_CHOICES):
            if name == f"ggml-{slug}.bin":
                return (idx, name)
        return (len(WHISPER_MODEL_CHOICES), name)

    models.sort(key=sort_key)
    return models


def whisper_model_display_name(path: str) -> str:
    name = os.path.basename(path).lower()
    for slug, label, _size in WHISPER_MODEL_CHOICES:
        if name == f"ggml-{slug}.bin":
            return label
    return os.path.basename(path)


def normalize_generated_subtitles(subtitles: list[dict]) -> list[dict]:
    """Cleans generated SRT/API output into the app's subtitle dict format."""
    cleaned: list[dict] = []
    for sub in subtitles:
        text = re.sub(r"\s+", " ", sub.get("text", "")).strip()
        if not text or text.upper() == "[BLANK_AUDIO]":
            continue
        start = max(0.0, float(sub.get("start", 0.0)))
        end = max(start + 0.05, float(sub.get("end", start)))
        cleaned.append({
            "start": start,
            "end": end,
            "text": text,
            "translation": "",
        })
    cleaned.sort(key=lambda s: s["start"])
    return cleaned


# --- Time, SRT & JSON Helpers ---

def detect_locale_from_filename(filepath: str) -> str:
    """Extracts a proper trailing locale, e.g. 'clip.de-DE.srt' -> 'de-DE'."""
    stem = os.path.splitext(os.path.basename(filepath))[0]
    match = re.search(
        r"[._-]([A-Za-z]{2,3}(?:-[A-Za-z0-9]{2,8}){1,3})$", stem
    )
    if not match:
        return ""
    return normalize_locale_tag(match.group(1))


def format_srt_time(seconds: float) -> str:
    seconds = max(0.0, seconds)
    hrs = int(seconds // 3600)
    mins = int((seconds % 3600) // 60)
    secs = int(seconds % 60)
    ms = int(round((seconds - int(seconds)) * 1000))
    if ms == 1000:
        secs += 1
        ms = 0
    return f"{hrs:02d}:{mins:02d}:{secs:02d},{ms:03d}"


def format_display_time(seconds: float) -> str:
    seconds = max(0.0, seconds)
    mins = int(seconds // 60)
    secs = seconds % 60
    return f"{mins:02d}:{secs:05.2f}"


def parse_srt_time(time_str: str) -> float:
    h, m, s_ms = time_str.strip().split(":")
    s, ms = s_ms.replace(".", ",").split(",")
    return int(h) * 3600 + int(m) * 60 + int(s) + int(ms) / 1000.0


def parse_srt_with_indices(content: str) -> tuple[list[dict], int | None]:
    """Parses SRT blocks and returns (subtitles, last_explicit_index_value)."""
    blocks = re.split(r"\n\s*\n", content.strip())
    subtitles = []
    last_index: int | None = None

    for block in blocks:
        lines = [line.strip() for line in block.splitlines() if line.strip()]
        if len(lines) >= 2:
            time_line_idx = 1 if "-->" in lines[1] else 0
            if "-->" not in lines[time_line_idx]:
                continue
            if time_line_idx == 1 and lines[0].isdigit():
                last_index = int(lines[0])
            start_str, end_str = lines[time_line_idx].split("-->")
            text = "\n".join(lines[time_line_idx + 1:])
            subtitles.append({
                "start": parse_srt_time(start_str),
                "end": parse_srt_time(end_str),
                "text": text,
                "translation": ""
            })
    return subtitles, last_index


def parse_srt(content: str) -> list[dict]:
    subtitles, _ = parse_srt_with_indices(content)
    return subtitles


def parse_json_subtitles(content: str) -> tuple[list[dict], dict[str, str]]:
    data = json.loads(content)
    metadata = {"source_locale": "", "translation_locale": ""}

    if isinstance(data, dict):
        raw_meta = data.get("metadata", {})
        if isinstance(raw_meta, dict):
            metadata["source_locale"] = normalize_locale_tag(
                str(raw_meta.get("source_locale", ""))
            )
            metadata["translation_locale"] = normalize_locale_tag(
                str(raw_meta.get("translation_locale", ""))
            )
        items = data.get("subtitles", [])
    else:
        items = data

    subtitles = []
    for item in items:
        subtitles.append({
            "start": max(0.0, float(item.get("start", 0.0))),
            "end": max(0.0, float(item.get("end", 0.0))),
            "text": str(item.get("text", "")),
            "translation": str(item.get("translation", ""))
        })
    return subtitles, metadata


def dump_srt(subtitles: list[dict], field: str = "text") -> str:
    output = []
    for idx, sub in enumerate(subtitles, start=1):
        start = format_srt_time(sub["start"])
        end = format_srt_time(sub["end"])
        content = sub.get(field, "")
        output.append(f"{idx}\n{start} --> {end}\n{content}")
    return "\n\n".join(output) + "\n"


def dump_json(
    subtitles: list[dict],
    source_locale: str = "",
    translation_locale: str = ""
) -> str:
    records = []
    for idx, sub in enumerate(subtitles, start=1):
        start = round(sub["start"], 3)
        end = round(sub["end"], 3)
        records.append({
            "index": idx,
            "start": start,
            "end": end,
            "duration": round(max(0.0, end - start), 3),
            "text": sub.get("text", ""),
            "translation": sub.get("translation", "")
        })

    payload = {
        "metadata": {
            "source_locale": normalize_locale_tag(source_locale),
            "translation_locale": normalize_locale_tag(translation_locale)
        },
        "subtitles": records
    }
    return json.dumps(payload, ensure_ascii=False, indent=2) + "\n"


def merge_subtitles_by_pause(subtitles: list[dict], pause_threshold_ms: int) -> list[tuple[dict, int]]:
    if not subtitles:
        return []

    ordered = sorted(copy.deepcopy(subtitles), key=lambda s: s["start"])
    threshold_sec = pause_threshold_ms / 1000.0

    merged: list[tuple[dict, int]] = [(ordered[0], 1)]
    for nxt in ordered[1:]:
        prev_sub, count = merged[-1]
        gap_sec = nxt["start"] - prev_sub["end"]
        if gap_sec <= threshold_sec + 1e-6:
            prev_sub["end"] = max(prev_sub["end"], nxt["end"])
            prev_sub["text"] = f"{prev_sub['text'].strip()} {nxt['text'].strip()}".strip()
            prev_tr = prev_sub.get("translation", "").strip()
            nxt_tr = nxt.get("translation", "").strip()
            if prev_tr or nxt_tr:
                prev_sub["translation"] = f"{prev_tr} {nxt_tr}".strip()
            merged[-1] = (prev_sub, count + 1)
        else:
            merged.append((nxt, 1))

    return merged


def apply_table_theme(table: QTableWidget):
    colors = get_theme_colors()
    table.setShowGrid(True)
    table.setStyleSheet(f"""
        QTableWidget {{
            gridline-color: {colors['grid']};
            border: 1px solid {colors['border']};
        }}
        QHeaderView::section {{
            background-color: {colors['header_bg']};
            color: {colors['header_fg']};
            padding: 4px 6px;
            border: none;
            border-right: 1px solid {colors['border']};
            border-bottom: 1px solid {colors['border']};
            font-weight: bold;
        }}
    """)


# --- Line Sequence Model ---

SEQUENCE_ORIGINAL = "original"
SEQUENCE_TRANSLATION = "translation_tts"
SEQUENCE_SILENCE = "silence"

BUILTIN_SEQUENCES: list[tuple[str, list[dict]]] = [
    (
        "Original Only",
        [{"type": SEQUENCE_ORIGINAL, "speed": 1.0}],
    ),
    (
        "Original → Pause → Translation (TTS)",
        [
            {"type": SEQUENCE_ORIGINAL, "speed": 1.0},
            {"type": SEQUENCE_SILENCE, "duration_ms": 1000},
            {"type": SEQUENCE_TRANSLATION, "speed": 1.0},
        ],
    ),
    (
        "Original → Pause → Translation (TTS) → Pause → Original",
        [
            {"type": SEQUENCE_ORIGINAL, "speed": 1.0},
            {"type": SEQUENCE_SILENCE, "duration_ms": 1000},
            {"type": SEQUENCE_TRANSLATION, "speed": 1.0},
            {"type": SEQUENCE_SILENCE, "duration_ms": 1000},
            {"type": SEQUENCE_ORIGINAL, "speed": 1.0},
        ],
    ),
    (
        "Translation (TTS) Only",
        [{"type": SEQUENCE_TRANSLATION, "speed": 1.0}],
    ),
]


def normalize_sequence_steps(steps) -> list[dict]:
    """Normalizes new step dicts and legacy token strings."""
    if not isinstance(steps, (list, tuple)):
        return [{"type": SEQUENCE_ORIGINAL, "speed": 1.0}]

    normalized: list[dict] = []
    for step in steps:
        if isinstance(step, str):
            if step == "orig":
                normalized.append({"type": SEQUENCE_ORIGINAL, "speed": 1.0})
            elif step == "trans":
                normalized.append({"type": SEQUENCE_TRANSLATION, "speed": 1.0})
            elif step == "pause":
                normalized.append({"type": SEQUENCE_SILENCE, "duration_ms": 1000})
            continue
        if not isinstance(step, dict):
            continue
        step_type = str(step.get("type", "")).strip()
        if step_type not in (
            SEQUENCE_ORIGINAL, SEQUENCE_TRANSLATION, SEQUENCE_SILENCE
        ):
            continue
        if step_type == SEQUENCE_SILENCE:
            try:
                duration_ms = int(step.get("duration_ms", 1000))
            except (TypeError, ValueError):
                duration_ms = 1000
            normalized.append({
                "type": SEQUENCE_SILENCE,
                "duration_ms": max(0, min(30000, duration_ms)),
            })
        else:
            try:
                speed = float(step.get("speed", 1.0))
            except (TypeError, ValueError):
                speed = 1.0
            normalized.append({
                "type": step_type,
                "speed": min(4.0, max(0.25, speed)),
            })

    if not normalized:
        normalized = [{"type": SEQUENCE_ORIGINAL, "speed": 1.0}]
    return normalized


def sequence_has_type(sequence: list[dict], step_type: str) -> bool:
    return any(step.get("type") == step_type for step in sequence)


def sequence_preview(sequence: list[dict]) -> str:
    labels = []
    for step in normalize_sequence_steps(sequence):
        step_type = step["type"]
        if step_type == SEQUENCE_ORIGINAL:
            labels.append(
                ("" if abs(step["speed"] - 1.0) < 1e-6 else f"{step['speed']:.2f}x ")
                + "Original"
            )
        elif step_type == SEQUENCE_TRANSLATION:
            labels.append(
                ("" if abs(step["speed"] - 1.0) < 1e-6 else f"{step['speed']:.2f}x ")
                + "Translation TTS"
            )
        else:
            labels.append(f"Silence {step['duration_ms']}ms")
    return " → ".join(labels)


def atempo_filter(speed: float) -> str:
    """Returns a comma-prefixed atempo chain for the given speed multiplier."""
    speed = min(4.0, max(0.25, float(speed)))
    if abs(speed - 1.0) < 1e-6:
        return ""
    filters: list[str] = []
    remaining = speed
    while remaining < 0.5 - 1e-9:
        filters.append("atempo=0.5")
        remaining /= 0.5
    while remaining > 2.0 + 1e-9:
        filters.append("atempo=2.0")
        remaining /= 2.0
    filters.append(f"atempo={remaining:.6f}")
    return "," + ",".join(filters)


_FFMPEG_FILTERS_CACHE: set[str] | None = None


def _ffmpeg_filter_available(name: str) -> bool:
    global _FFMPEG_FILTERS_CACHE
    if _FFMPEG_FILTERS_CACHE is None:
        filters: set[str] = set()
        try:
            result = subprocess.run(
                ["ffmpeg", "-hide_banner", "-filters"],
                check=False,
                capture_output=True,
                text=True,
                timeout=5,
            )
            for line in (result.stdout or "").splitlines():
                parts = line.split()
                if len(parts) >= 3 and "->" in parts[2]:
                    filters.add(parts[1])
        except (OSError, subprocess.SubprocessError):
            pass
        _FFMPEG_FILTERS_CACHE = filters
    return name in _FFMPEG_FILTERS_CACHE


def audio_speed_filter(
    speed: float,
    engine: str = SPEED_ENGINE_ATEMPO
) -> str:
    """Returns a comma-prefixed speed filter for export or preview."""
    speed = min(4.0, max(0.25, float(speed)))
    if abs(speed - 1.0) < 1e-6:
        return ""
    if (
        engine == SPEED_ENGINE_RUBBERBAND
        and _ffmpeg_filter_available("rubberband")
    ):
        return (
            f",rubberband=tempo={speed:.6f}:pitch=1:"
            "transients=crisp:detector=compound:phase=laminar:"
            "window=standard:smoothing=off:formant=preserved:"
            "pitchq=quality:channels=together"
        )
    return atempo_filter(speed)


def default_speed_engine() -> str:
    return (
        SPEED_ENGINE_RUBBERBAND
        if _ffmpeg_filter_available("rubberband")
        else SPEED_ENGINE_ATEMPO
    )


def resolve_speed_engine(engine: str) -> str:
    engine = str(engine or "").strip().lower()
    if engine not in (SPEED_ENGINE_RUBBERBAND, SPEED_ENGINE_ATEMPO):
        engine = default_speed_engine()
    if (
        engine == SPEED_ENGINE_RUBBERBAND
        and not _ffmpeg_filter_available("rubberband")
    ):
        return SPEED_ENGINE_ATEMPO
    return engine


def load_speed_preview_speed() -> float:
    try:
        value = float(
            _app_settings().value("export/speed_preview_speed", 0.5)
        )
    except (TypeError, ValueError):
        value = 0.5
    return min(4.0, max(0.25, value))


def save_speed_preview_speed(speed: float):
    try:
        settings = _app_settings()
        settings.setValue(
            "export/speed_preview_speed",
            float(min(4.0, max(0.25, speed)))
        )
        settings.sync()
    except Exception:
        pass


def normalize_sequence_definition(value: dict) -> dict:
    value = value if isinstance(value, dict) else {}
    return {
        "steps": normalize_sequence_steps(value.get("steps", [])),
        "speed_engine": resolve_speed_engine(value.get("speed_engine", "")),
    }


def load_custom_sequences() -> dict[str, dict]:
    try:
        raw = _app_settings().value("sequences/custom", "")
    except Exception:
        return {}
    if isinstance(raw, dict):
        data = raw
    elif isinstance(raw, str) and raw.strip():
        try:
            data = json.loads(raw)
        except ValueError:
            return {}
    else:
        return {}
    if not isinstance(data, dict):
        return {}

    result: dict[str, dict] = {}
    for name, value in data.items():
        clean_name = str(name).strip()
        if clean_name and isinstance(value, dict):
            result[clean_name] = normalize_sequence_definition(value)
    return result


def save_custom_sequences(sequences: dict[str, dict]):
    payload = {
        str(name).strip(): normalize_sequence_definition(value)
        for name, value in sequences.items()
        if str(name).strip() and isinstance(value, dict)
    }
    settings = _app_settings()
    settings.setValue("sequences/custom", json.dumps(payload, ensure_ascii=False))
    settings.sync()


def probe_video_info(media_path: str) -> dict | None:
    if not media_path or not os.path.isfile(media_path):
        return None
    cmd = [
        "ffprobe", "-v", "error",
        "-select_streams", "v",
        "-show_entries",
        "stream=index,width,height,avg_frame_rate:"
        "stream_disposition=attached_pic",
        "-of", "json",
        media_path,
    ]
    try:
        output = subprocess.check_output(
            cmd, text=True, stderr=subprocess.DEVNULL
        )
        data = json.loads(output)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None

    streams = data.get("streams") if isinstance(data, dict) else None
    if not streams:
        return None

    artwork = None
    for stream in streams:
        try:
            width = int(stream.get("width") or 0)
            height = int(stream.get("height") or 0)
        except (TypeError, ValueError):
            continue
        if width <= 0 or height <= 0:
            continue
        width -= width % 2
        height -= height % 2

        disposition = stream.get("disposition") or {}
        attached = bool(disposition.get("attached_pic"))
        if attached:
            if artwork is None:
                artwork = {
                    "attached_pic": True,
                    "stream_index": int(stream.get("index") or 0),
                    "width": width,
                    "height": height,
                }
            continue

        fps = 0.0
        rate = str(stream.get("avg_frame_rate") or "")
        if "/" in rate:
            try:
                numerator, denominator = rate.split("/", 1)
                if int(denominator) > 0:
                    candidate = int(numerator) / int(denominator)
                    if 1.0 <= candidate <= 120.0:
                        fps = candidate
            except (TypeError, ValueError, ZeroDivisionError):
                pass
        if fps > 0.0:
            return {
                "attached_pic": False,
                "width": width,
                "height": height,
                "fps": fps,
            }

    return artwork


def build_media_export_items(
    subtitles: list[dict],
    duration_sec: float,
    padding_sec: float,
    needs_orig: bool,
    needs_trans: bool,
    prevent_overlap: bool = True
) -> list[dict]:
    """Builds the per-line items used by media exports."""
    padding_sec = max(0.0, float(padding_sec))
    candidates: list[tuple[dict, float, float]] = []
    for source_index, sub in enumerate(subtitles, start=1):
        raw_start = max(0.0, float(sub["start"]))
        raw_end = float(sub["end"])
        if duration_sec > 0:
            raw_end = min(duration_sec, raw_end)
        start = max(0.0, raw_start - padding_sec)
        end = raw_end + padding_sec
        if duration_sec > 0:
            end = min(duration_sec, end)
        tr_text = sub.get("translation", "").strip()

        has_valid_orig = end > start + 0.005
        has_valid_trans = bool(tr_text)

        if needs_orig and not needs_trans and not has_valid_orig:
            continue
        if needs_trans and not needs_orig and not has_valid_trans:
            continue
        if not has_valid_orig and not has_valid_trans:
            continue

        item = {
            "source_index": source_index,
            "start": start,
            "end": end,
            "has_orig": has_valid_orig,
            "text": str(sub.get("text", "")).strip(),
            "translation": tr_text,
            "tts_wav": None,
        }
        candidates.append((item, raw_start, raw_end))

    if prevent_overlap:
        two_padding = 2.0 * padding_sec
        for idx in range(len(candidates) - 1):
            item, _raw_start, raw_end = candidates[idx]
            next_item, next_raw_start, _next_raw_end = candidates[idx + 1]
            if next_raw_start < raw_end:
                # Genuine subtitle overlap: don't add padding into it.
                item["end"] = raw_end
                next_item["start"] = next_raw_start
            elif next_raw_start - raw_end < two_padding:
                # Split the available gap so source audio is not repeated.
                boundary = (raw_end + next_raw_start) / 2.0
                item["end"] = boundary
                next_item["start"] = boundary

    items = [item for item, _raw_start, _raw_end in candidates]
    for item in items:
        item["has_orig"] = item["end"] > item["start"] + 0.005
    return items


def compute_media_gaps(
    items: list[dict],
    duration_sec: float,
    include_media_between: bool,
    exclude_intro_outro: bool,
    min_gap_sec: float
) -> tuple[dict[int, tuple[float, float]], tuple[float, float] | None]:
    """Returns gaps before line indexes and the outro gap, if any."""
    gap_before: dict[int, tuple[float, float]] = {}
    gap_after_last: tuple[float, float] | None = None
    if not include_media_between or not items:
        return gap_before, gap_after_last

    if not exclude_intro_outro and items[0]["start"] > min_gap_sec:
        gap_before[0] = (0.0, items[0]["start"])

    for idx in range(len(items) - 1):
        gap_start = items[idx]["end"]
        gap_end = items[idx + 1]["start"]
        if gap_end > gap_start + min_gap_sec:
            gap_before[idx + 1] = (gap_start, gap_end)

    if (
        not exclude_intro_outro
        and duration_sec > items[-1]["end"] + min_gap_sec
    ):
        gap_after_last = (items[-1]["end"], duration_sec)

    return gap_before, gap_after_last


def _partial_file_path(path: str) -> str:
    root, ext = os.path.splitext(path)
    return f"{root}.part{ext}"


def _export_cache_root() -> str:
    xdg_cache = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = xdg_cache if xdg_cache else os.path.expanduser("~/.cache")
    root = os.path.join(base, "subtitle-editor", "export_cache")
    try:
        os.makedirs(root, exist_ok=True)
        if not os.access(root, os.W_OK):
            raise OSError("Export cache directory is not writable.")
        return root
    except OSError:
        fallback = os.path.join(
            tempfile.gettempdir(), "subtitle-editor-export-cache"
        )
        try:
            os.makedirs(fallback, exist_ok=True)
            return fallback
        except OSError:
            return tempfile.gettempdir()


def _shared_cache_dir(category: str) -> str:
    path = os.path.join(
        _export_cache_root(), "_shared", category
    )
    try:
        os.makedirs(path, exist_ok=True)
    except OSError:
        pass
    return path


def _touch_cache_file(path: str):
    try:
        os.utime(path, None)
    except OSError:
        pass


def _evict_shared_cache(shared_root: str):
    now = time.time()
    entries: list[tuple[float, int, str]] = []
    try:
        for root, _dirs, files in os.walk(shared_root):
            for name in files:
                full = os.path.join(root, name)
                try:
                    stat = os.stat(full)
                except OSError:
                    continue
                entries.append((stat.st_mtime, stat.st_size, full))
    except OSError:
        return

    for mtime, _size, full in entries:
        if now - mtime > EXPORT_CACHE_MAX_AGE_SEC:
            try:
                os.remove(full)
            except OSError:
                pass

    remaining = [
        (mtime, size, full)
        for mtime, size, full in entries
        if os.path.isfile(full)
    ]
    max_bytes = EXPORT_CACHE_MAX_BYTES // 2
    total = sum(size for _mtime, size, _full in remaining)
    if total <= max_bytes:
        return
    for mtime, size, full in sorted(remaining):
        if total <= max_bytes:
            break
        if now - mtime < 3600:
            continue
        try:
            os.remove(full)
            total -= size
        except OSError:
            pass


def _directory_size(path: str) -> int:
    total = 0
    try:
        for root, _dirs, files in os.walk(path):
            for name in files:
                try:
                    total += os.path.getsize(os.path.join(root, name))
                except OSError:
                    pass
    except OSError:
        pass
    return total


def _evict_export_cache(cache_root: str, keep_dir: str):
    _evict_shared_cache(os.path.join(cache_root, "_shared"))
    keep_abs = os.path.abspath(keep_dir) if keep_dir else ""
    now = time.time()
    entries: list[tuple[float, str]] = []
    try:
        names = os.listdir(cache_root)
    except OSError:
        return

    for name in names:
        if name == "_shared":
            continue
        full = os.path.join(cache_root, name)
        if not os.path.isdir(full):
            continue
        if keep_abs and os.path.abspath(full) == keep_abs:
            continue
        try:
            mtime = os.path.getmtime(full)
        except OSError:
            continue
        entries.append((mtime, full))

    for mtime, full in sorted(entries):
        if now - mtime > EXPORT_CACHE_MAX_AGE_SEC:
            shutil.rmtree(full, ignore_errors=True)

    remaining = [
        (mtime, full) for mtime, full in entries
        if os.path.isdir(full)
    ]
    total = sum(_directory_size(full) for _mtime, full in remaining)
    if total <= EXPORT_CACHE_MAX_BYTES:
        return

    for mtime, full in sorted(remaining):
        if total <= EXPORT_CACHE_MAX_BYTES:
            break
        if now - mtime < 3600:
            continue
        size = _directory_size(full)
        shutil.rmtree(full, ignore_errors=True)
        total -= size


# --- Background Media Export Worker (QThread) ---

class ExportProgressDialog(QDialog):
    cancelled = pyqtSignal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Export Media Clips")
        self.setWindowModality(Qt.WindowModality.WindowModal)
        self.setMinimumWidth(420)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        self.lbl_stage = QLabel("Preparing media export...")
        layout.addWidget(self.lbl_stage)

        self.bar_stage = QProgressBar()
        self.bar_stage.setRange(0, 100)
        self.bar_stage.setValue(0)
        layout.addWidget(self.bar_stage)

        self.lbl_final = QLabel("")
        self.bar_final = QProgressBar()
        self.bar_final.setRange(0, 100)
        self.bar_final.setValue(0)
        self.lbl_final.hide()
        self.bar_final.hide()
        layout.addWidget(self.lbl_final)
        layout.addWidget(self.bar_final)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Cancel
        )
        self.btn_cancel = buttons.button(
            QDialogButtonBox.StandardButton.Cancel
        )
        buttons.rejected.connect(self._request_cancel)
        layout.addWidget(buttons)

    def set_stage_progress(self, current: int, total: int, message: str):
        self.lbl_stage.setText(message)
        total = max(1, int(total))
        self.bar_stage.setRange(0, total)
        self.bar_stage.setValue(max(0, min(int(current), total)))

    def set_final_progress(self, percent: int, message: str):
        percent = max(0, min(100, int(percent)))
        self.lbl_final.show()
        self.bar_final.show()
        self.bar_final.setValue(percent)
        self.lbl_final.setText(f"{message} {percent}%")

    def _request_cancel(self):
        self.btn_cancel.setEnabled(False)
        self.lbl_stage.setText("Cancelling export...")
        self.cancelled.emit()

    def reject(self):
        if self.btn_cancel.isEnabled():
            self._request_cancel()
            return
        super().reject()


class _ExportCancelled(Exception):
    pass


class MediaExportWorker(QThread):
    progress_updated = pyqtSignal(int, int, str)  # current, total, status_message
    final_progress_updated = pyqtSignal(int, str) # percent, status_message
    export_finished = pyqtSignal(str)             # summary message
    export_failed = pyqtSignal(str)               # error message
    export_cancelled = pyqtSignal()

    def __init__(
        self,
        media_path: str,
        subtitles: list[dict],
        duration_sec: float,
        options: dict,
        target_path: str,
        parent=None
    ):
        super().__init__(parent)
        self.media_path = media_path
        self.subtitles = subtitles
        self.duration_sec = duration_sec
        self.options = options
        self.target_path = target_path
        self._cancelled = False
        self._job_dir = ""
        self._speed_engine = SPEED_ENGINE_ATEMPO

    def cancel(self):
        self._cancelled = True

    @staticmethod
    def _file_ready(path: str) -> bool:
        try:
            return os.path.isfile(path) and os.path.getsize(path) > 0
        except OSError:
            return False

    @staticmethod
    def _wav_ready(path: str) -> bool:
        try:
            with wave.open(path, "rb") as handle:
                return handle.getnframes() > 0 and handle.getframerate() > 0
        except (OSError, wave.Error):
            return False

    @staticmethod
    def _clean_part_files(directory: str):
        if not directory or not os.path.isdir(directory):
            return
        for root, _dirs, files in os.walk(directory):
            for name in files:
                if ".part." not in name:
                    continue
                try:
                    os.remove(os.path.join(root, name))
                except OSError:
                    pass

    @staticmethod
    def _transfer_cached_file(cache_path: str, target_path: str):
        target_dir = os.path.dirname(target_path)
        part_path = _partial_file_path(target_path)
        try:
            if os.path.exists(part_path):
                os.remove(part_path)
        except OSError:
            pass
        try:
            try:
                os.link(cache_path, part_path)
            except OSError:
                shutil.copy2(cache_path, part_path)
            os.replace(part_path, target_path)
        except Exception:
            try:
                if os.path.exists(part_path):
                    os.remove(part_path)
            except OSError:
                pass
            raise

    def _cache_key(self, signature: dict) -> str:
        payload = json.dumps(
            signature,
            sort_keys=True,
            ensure_ascii=False,
            default=str
        )
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()

    def _source_audio_cache_path(self) -> str:
        media_stat: dict = {"path": os.path.realpath(self.media_path)}
        try:
            stat = os.stat(self.media_path)
            media_stat["size"] = stat.st_size
            media_stat["mtime_ns"] = stat.st_mtime_ns
        except OSError:
            pass
        payload = json.dumps(
            {
                "version": 1,
                "format": "wav_44100_stereo_s16le",
                "media": media_stat,
            },
            sort_keys=True,
        )
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        return os.path.join(
            _shared_cache_dir("source_audio"), f"{digest}.wav"
        )

    @staticmethod
    def _normalize_tts_text(text: str) -> str:
        return re.sub(r"\s+", " ", str(text)).strip()

    def _tts_cache_path(
        self,
        text: str,
        locale_code: str,
        voice_id: str,
        config: dict
    ) -> str:
        payload = json.dumps(
            {
                "version": 1,
                "text": self._normalize_tts_text(text),
                "locale": str(locale_code or ""),
                "voice": str(voice_id or ""),
                "normalize": False,
                "config": config,
            },
            sort_keys=True,
            ensure_ascii=False,
            default=str,
        )
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        return os.path.join(
            _shared_cache_dir("tts"), f"{digest}.wav"
        )

    def _cache_note(self) -> str:
        if self._job_dir:
            return (
                "\n\nCompleted segments were cached. Retrying this export "
                "with the same media and settings will resume from the "
                "cached work."
            )
        return ""

    @staticmethod
    def _terminate_process(proc):
        try:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
        except OSError:
            pass

    @staticmethod
    def _parse_ffmpeg_time(value: str) -> float:
        try:
            parts = value.split(":")
            if len(parts) == 3:
                return (
                    int(parts[0]) * 3600
                    + int(parts[1]) * 60
                    + float(parts[2])
                )
        except (TypeError, ValueError):
            pass
        return 0.0

    def _run_ffmpeg_with_progress(
        self,
        cmd: list[str],
        duration: float,
        label: str,
        cwd: str | None = None
    ):
        full_cmd = list(cmd)
        if full_cmd:
            full_cmd[1:1] = ["-progress", "pipe:1", "-nostats"]
        self.final_progress_updated.emit(0, label)
        duration = max(0.001, float(duration))
        stderr_file = tempfile.TemporaryFile()
        try:
            proc = subprocess.Popen(
                full_cmd,
                cwd=cwd,
                stdout=subprocess.PIPE,
                stderr=stderr_file,
                text=True,
                bufsize=1,
            )
        except Exception:
            stderr_file.close()
            raise

        last_percent = -1
        try:
            if proc.stdout is not None:
                for raw_line in proc.stdout:
                    if self._cancelled:
                        self._terminate_process(proc)
                        raise _ExportCancelled()
                    line = raw_line.strip()
                    if "=" not in line:
                        continue
                    key, value = line.split("=", 1)
                    if key in ("out_time_us", "out_time_ms"):
                        try:
                            time_sec = float(value) / 1_000_000.0
                        except ValueError:
                            continue
                    elif key == "out_time":
                        time_sec = self._parse_ffmpeg_time(value)
                    elif key == "progress" and value == "end":
                        if last_percent != 100:
                            last_percent = 100
                            self.final_progress_updated.emit(100, label)
                        continue
                    else:
                        continue
                    percent = max(
                        0,
                        min(100, int(time_sec * 100 / duration))
                    )
                    if percent != last_percent:
                        last_percent = percent
                        self.final_progress_updated.emit(percent, label)
            returncode = proc.wait()
            stderr_file.seek(0)
            stderr_bytes = stderr_file.read()
            if self._cancelled:
                raise _ExportCancelled()
            if returncode != 0:
                raise subprocess.CalledProcessError(
                    returncode,
                    full_cmd,
                    output=None,
                    stderr=stderr_bytes,
                )
            if last_percent != 100:
                self.final_progress_updated.emit(100, label)
        except _ExportCancelled:
            self._terminate_process(proc)
            raise
        except Exception:
            self._terminate_process(proc)
            raise
        finally:
            if proc.stdout is not None:
                try:
                    proc.stdout.close()
                except OSError:
                    pass
            stderr_file.close()

    def _run_audio_tasks(
        self,
        tasks: list[tuple[str, object]],
        start_step: int,
        total_steps: int
    ) -> tuple[int, bool]:
        """Renders independent audio tasks in parallel."""
        if not tasks:
            return start_step, self._cancelled

        step = start_step
        if EXPORT_AUDIO_WORKERS <= 1 or len(tasks) == 1:
            for label, fn in tasks:
                if self._cancelled:
                    return step, True
                fn()
                step += 1
                self.progress_updated.emit(step, total_steps, label)
            return step, False

        def guarded(fn):
            if self._cancelled:
                return False
            fn()
            return True

        workers = min(EXPORT_AUDIO_WORKERS, len(tasks))
        with ThreadPoolExecutor(max_workers=workers) as executor:
            future_map = {
                executor.submit(guarded, fn): label
                for label, fn in tasks
            }
            try:
                for future in as_completed(future_map):
                    label = future_map[future]
                    if not future.result():
                        continue
                    step += 1
                    self.progress_updated.emit(step, total_steps, label)
            except Exception:
                for future in future_map:
                    future.cancel()
                raise
        return step, self._cancelled

    def run(self):
        mode = self.options["mode"]                         # "separate" | "concat"
        sequence = normalize_sequence_steps(self.options["sequence"])
        ext = self.options["ext"]                           # "wav" | "mp3" | "m4a"
        padding_sec = self.options["padding_ms"] / 1000.0
        line_pause_sec = self.options["line_pause_ms"] / 1000.0
        prevent_source_overlap = bool(
            self.options.get("prevent_source_overlap", True)
        )
        tts_locale = self.options["tts_locale"]
        tts_voice = self.options["tts_voice"]
        tts_config = self.options.get("tts_config") or tts_settings_snapshot()
        burn_subtitles = bool(self.options.get("burn_subtitles", True))
        use_ass_styling = bool(self.options.get("use_ass_styling", True))
        speed_engine = resolve_speed_engine(
            self.options.get("speed_engine", SPEED_ENGINE_ATEMPO)
        )
        self._speed_engine = speed_engine

        needs_orig = sequence_has_type(sequence, SEQUENCE_ORIGINAL)
        needs_trans = sequence_has_type(sequence, SEQUENCE_TRANSLATION)
        is_video = ext in VIDEO_EXPORT_FORMATS
        include_media_between = (
            mode == "concat"
            and bool(self.options.get("include_media_between", False))
        )
        exclude_intro_outro = (
            include_media_between
            and bool(self.options.get("exclude_intro_outro", False))
        )
        if include_media_between:
            line_pause_sec = 0.0
        needs_source_media = needs_orig or include_media_between

        codec_args = {
            "wav": ["-c:a", "pcm_s16le"],
            "mp3": ["-c:a", "libmp3lame", "-b:a", "192k"],
            "m4a": ["-c:a", "aac", "-b:a", "192k"],
        }.get(ext, ["-c:a", "aac", "-b:a", "192k"])

        items = build_media_export_items(
            self.subtitles,
            self.duration_sec,
            padding_sec,
            needs_orig,
            needs_trans,
            prevent_overlap=prevent_source_overlap
        )

        if not items:
            self.export_failed.emit("No valid subtitle lines or translations found to export.")
            return

        video_info = self._probe_video_info() if is_video else None
        real_video = bool(
            is_video
            and video_info
            and not video_info.get("attached_pic")
            and self.media_path
            and os.path.isfile(self.media_path)
        )
        static_video = bool(
            is_video and mode == "concat" and not real_video
        )
        min_gap_sec = MIN_MEDIA_GAP_SEC if is_video else 0.001
        gap_before, gap_after_last = compute_media_gaps(
            items,
            self.duration_sec,
            include_media_between,
            exclude_intro_outro,
            min_gap_sec
        )

        gap_count = len(gap_before) + (1 if gap_after_last else 0)

        total_steps = len(items) * (2 if needs_trans else 1)
        if needs_source_media:
            total_steps += 1
        if is_video and not static_video:
            total_steps += len(items)
        if include_media_between:
            total_steps += gap_count * (
                1 if static_video else (2 if is_video else 1)
            )
        if mode == "concat":
            total_steps += 1
        step = 0
        media_stat = None
        if self.media_path:
            try:
                media_stat_obj = os.stat(self.media_path)
                media_stat = {
                    "path": os.path.realpath(self.media_path),
                    "size": media_stat_obj.st_size,
                    "mtime_ns": media_stat_obj.st_mtime_ns,
                }
            except OSError:
                media_stat = {"path": self.media_path}
        subs_sig = [
            {
                "start": float(sub.get("start", 0.0)),
                "end": float(sub.get("end", 0.0)),
                "text": str(sub.get("text", "")),
                "translation": str(sub.get("translation", "")),
            }
            for sub in sorted(
                self.subtitles, key=lambda s: s.get("start", 0.0)
            )
        ]
        signature = {
            "version": EXPORT_CACHE_VERSION,
            "media": media_stat,
            "duration_sec": float(self.duration_sec),
            "subtitles": subs_sig,
            "options": {
                "mode": mode,
                "ext": ext,
                "sequence": sequence,
                "padding_ms": int(round(padding_sec * 1000)),
                "prevent_source_overlap": prevent_source_overlap,
                "line_pause_ms": int(round(line_pause_sec * 1000)),
                "include_media_between": include_media_between,
                "exclude_intro_outro": exclude_intro_outro,
                "tts_locale": tts_locale,
                "tts_voice": tts_voice,
                "tts_config": tts_config,
                "burn_subtitles": burn_subtitles,
                "use_ass_styling": use_ass_styling,
                "speed_engine": speed_engine,
            },
        }
        try:
            cache_root = _export_cache_root()
            job_key = self._cache_key(signature)
            tmp_dir = os.path.join(cache_root, job_key)
            os.makedirs(tmp_dir, exist_ok=True)
            self._job_dir = tmp_dir
            try:
                os.utime(tmp_dir, None)
            except OSError:
                pass
            _evict_export_cache(cache_root, tmp_dir)
            self._clean_part_files(tmp_dir)
        except OSError as exc:
            self.export_failed.emit(
                f"Could not prepare the export cache directory:\n{exc}"
            )
            return
        succeeded = False

        try:
            artwork_path = ""
            if is_video and video_info and video_info.get("attached_pic"):
                artwork_path = self._extract_cover_art(
                    tmp_dir, int(video_info.get("stream_index") or 0)
                )
                if not artwork_path:
                    video_info = None

            source_audio_path = ""
            if needs_source_media:
                step += 1
                self.progress_updated.emit(
                    step, total_steps, "Extracting source audio..."
                )
                source_audio_path = self._extract_source_audio(
                    tmp_dir, required=needs_orig
                )
                if self._cancelled:
                    self.export_cancelled.emit()
                    return

            # Stage 1: Synthesize offline TTS WAV files if the sequence uses them.
            if needs_trans:
                stage_start = step
                stage_end = step + len(items)
                staging_dir = os.path.join(tmp_dir, "tts_staging")
                if os.path.isdir(staging_dir):
                    shutil.rmtree(staging_dir, ignore_errors=True)

                tts_paths: list[tuple[dict, str]] = []
                missing_by_path: dict[str, tuple[str, str]] = {}
                for item in items:
                    if not item["translation"]:
                        continue
                    cache_path = self._tts_cache_path(
                        item["translation"],
                        tts_locale,
                        tts_voice,
                        tts_config,
                    )
                    tts_paths.append((item, cache_path))
                    if self._wav_ready(cache_path):
                        _touch_cache_file(cache_path)
                        item["tts_wav"] = cache_path
                    else:
                        missing_by_path.setdefault(
                            cache_path,
                            (item["translation"], cache_path),
                        )
                missing_tts = list(missing_by_path.values())

                if missing_tts:
                    os.makedirs(staging_dir, exist_ok=True)

                    def on_tts_progress(done: int, total: int):
                        self.progress_updated.emit(
                            stage_start + min(done, len(missing_tts)),
                            total_steps,
                            f"Synthesizing offline TTS ({done}/{total})..."
                        )

                    try:
                        try:
                            wav_paths = OfflineTTSEngine.synthesize_many_to_wav(
                                [
                                    text for text, _path in missing_tts
                                ],
                                staging_dir,
                                locale_code=tts_locale,
                                voice_id=tts_voice,
                                config=tts_config,
                                normalize=False,
                                progress_callback=on_tts_progress
                            )
                            if len(wav_paths) != len(missing_tts):
                                raise RuntimeError(
                                    f"Batch TTS returned {len(wav_paths)} file(s) "
                                    f"for {len(missing_tts)} line(s)."
                                )
                            for (_text, cache_path), wav_path in zip(
                                missing_tts, wav_paths
                            ):
                                os.replace(wav_path, cache_path)
                                _touch_cache_file(cache_path)
                        except Exception as batch_error:
                            self.progress_updated.emit(
                                stage_start, total_steps,
                                "Batch TTS failed; retrying line by line..."
                            )
                            for idx, (text, cache_path) in enumerate(
                                missing_tts, start=1
                            ):
                                if self._cancelled:
                                    self.export_cancelled.emit()
                                    return
                                step = stage_start + idx
                                self.progress_updated.emit(
                                    step, total_steps,
                                    f"Synthesizing offline TTS "
                                    f"({idx}/{len(missing_tts)})..."
                                )
                                part_path = os.path.join(
                                    tmp_dir, f"tts_part_{idx:05d}.wav"
                                )
                                try:
                                    OfflineTTSEngine.synthesize_to_wav(
                                        text=text,
                                        out_wav_path=part_path,
                                        locale_code=tts_locale,
                                        voice_id=tts_voice,
                                        config=tts_config,
                                        normalize=False
                                    )
                                    os.replace(part_path, cache_path)
                                    _touch_cache_file(cache_path)
                                except Exception as exc:
                                    for leftover in (
                                        part_path,
                                        part_path + ".raw_tts.wav",
                                    ):
                                        try:
                                            if os.path.exists(leftover):
                                                os.remove(leftover)
                                        except OSError:
                                            pass
                                    raise RuntimeError(
                                        f"TTS failed: {exc}\n\n"
                                        f"Batch attempt failed with:\n"
                                        f"{batch_error}"
                                    ) from exc
                    finally:
                        shutil.rmtree(staging_dir, ignore_errors=True)
                else:
                    self.progress_updated.emit(
                        stage_start, total_steps,
                        "Using cached offline TTS..."
                    )

                for item, cache_path in tts_paths:
                    if not self._wav_ready(cache_path):
                        raise RuntimeError(
                            f"TTS output is missing for line "
                            f"{item['source_index']}."
                        )
                    item["tts_wav"] = cache_path
                step = stage_end

            # Stage 2: Assemble via FFmpeg
            if mode == "separate":
                line_media = source_audio_path or self.media_path
                audio_tasks: list[tuple[str, object]] = []
                for idx, item in enumerate(items, start=1):
                    if is_video:
                        video_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.{ext}"
                        )
                        if self._file_ready(video_path):
                            continue
                        audio_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.wav"
                        )
                        if self._wav_ready(audio_path):
                            audio_tasks.append((
                                f"Using cached audio for line "
                                f"{idx}/{len(items)}...",
                                lambda: None
                            ))
                        else:
                            audio_tasks.append((
                                f"Rendering audio for line "
                                f"{idx}/{len(items)}...",
                                functools.partial(
                                    self._render_single_line_file,
                                    item,
                                    sequence,
                                    ["-c:a", "pcm_s16le"],
                                    audio_path,
                                    line_media
                                )
                            ))
                    else:
                        clip_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.{ext}"
                        )
                        if self._file_ready(clip_path):
                            audio_tasks.append((
                                f"Using cached clip for line "
                                f"{idx}/{len(items)}...",
                                lambda: None
                            ))
                        else:
                            audio_tasks.append((
                                f"Rendering clip ({idx}/{len(items)})...",
                                functools.partial(
                                    self._render_single_line_file,
                                    item,
                                    sequence,
                                    codec_args,
                                    clip_path,
                                    line_media
                                )
                            ))

                step, cancelled = self._run_audio_tasks(
                    audio_tasks, step, total_steps
                )
                if cancelled:
                    self.export_cancelled.emit()
                    return

                exported_count = 0
                separate_outputs: list[tuple[str, str]] = []
                for idx, item in enumerate(items, start=1):
                    if self._cancelled:
                        self.export_cancelled.emit()
                        return

                    filename = f"{idx:04d}_{item['start']:.2f}-{item['end']:.2f}.{ext}"
                    out_file = os.path.join(self.target_path, filename)

                    if is_video:
                        audio_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.wav"
                        )
                        video_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.{ext}"
                        )
                        video_ready = self._file_ready(video_path)

                        if video_ready:
                            step += 2
                            self.progress_updated.emit(
                                step, total_steps,
                                f"Using cached video for line "
                                f"{idx}/{len(items)}..."
                            )
                        else:
                            if not self._wav_ready(audio_path):
                                continue
                            step_durations = self._line_step_durations(
                                item, sequence, line_media
                            )
                            if not step_durations:
                                continue
                            step += 1
                            self.progress_updated.emit(
                                step, total_steps,
                                f"Rendering video for line "
                                f"{idx}/{len(items)}..."
                            )
                            try:
                                self._render_video_line(
                                    item, step_durations, audio_path,
                                    video_path, ext,
                                    video_info, artwork_path, burn_subtitles,
                                    use_ass_styling, tmp_dir, idx
                                )
                            except Exception as exc:
                                raise RuntimeError(
                                    f"Line {item['source_index']} "
                                    f"({format_srt_time(item['start'])} → "
                                    f"{format_srt_time(item['end'])}): {exc}"
                                ) from exc
                            video_ready = self._file_ready(video_path)
                        if not video_ready:
                            continue
                        separate_outputs.append((video_path, out_file))
                    else:
                        clip_path = os.path.join(
                            tmp_dir, f"line_{idx:05d}.{ext}"
                        )
                        if not self._file_ready(clip_path):
                            continue
                        separate_outputs.append((clip_path, out_file))
                    exported_count += 1

                    if self._cancelled:
                        self.export_cancelled.emit()
                        return
                self.progress_updated.emit(
                    step, total_steps,
                    "Writing output files..."
                )
                total_outputs = len(separate_outputs)
                if total_outputs:
                    self.final_progress_updated.emit(
                        0, "Writing output files..."
                    )
                for output_index, (cache_path, out_file) in enumerate(
                    separate_outputs, start=1
                ):
                    if self._cancelled:
                        self.export_cancelled.emit()
                        return
                    self._transfer_cached_file(cache_path, out_file)
                    if total_outputs:
                        self.final_progress_updated.emit(
                            int(output_index * 100 / total_outputs),
                            "Writing output files..."
                        )
                succeeded = True
                self.export_finished.emit(
                    f"Exported {exported_count} media clip(s) to:\n{self.target_path}"
                )
            else:
                if is_video:
                    segments: list[str] = []
                    segment_durations: list[float] = []
                    audio_segments: list[str] = []

                    gap_specs: list[tuple[int, float, float]] = []
                    if include_media_between:
                        gap_index = 0
                        if 0 in gap_before:
                            gap_index += 1
                            gap_specs.append(
                                (gap_index, *gap_before[0])
                            )
                        for row_idx in range(1, len(items) + 1):
                            if row_idx in gap_before:
                                gap_index += 1
                                gap_specs.append(
                                    (gap_index, *gap_before[row_idx])
                                )
                        if gap_after_last is not None:
                            gap_index += 1
                            gap_specs.append(
                                (gap_index, *gap_after_last)
                            )

                    gap_media_path = source_audio_path
                    line_media = source_audio_path or self.media_path
                    audio_tasks: list[tuple[str, object]] = []
                    for row_idx, item in enumerate(items, start=1):
                        audio_path = os.path.join(
                            tmp_dir, f"line_{row_idx:05d}.wav"
                        )
                        if self._wav_ready(audio_path):
                            audio_tasks.append((
                                f"Using cached audio for line "
                                f"{row_idx}/{len(items)}...",
                                lambda: None
                            ))
                        else:
                            audio_tasks.append((
                                f"Rendering audio for line "
                                f"{row_idx}/{len(items)}...",
                                functools.partial(
                                    self._render_single_line_file,
                                    item,
                                    sequence,
                                    ["-c:a", "pcm_s16le"],
                                    audio_path,
                                    line_media
                                )
                            ))
                    for tag, gap_start, gap_end in gap_specs:
                        gap_audio_path = os.path.join(
                            tmp_dir, f"gap_audio_{tag:05d}.wav"
                        )
                        if self._wav_ready(gap_audio_path):
                            audio_tasks.append((
                                f"Using cached media gap audio "
                                f"{tag}/{gap_count}...",
                                lambda: None
                            ))
                        else:
                            def render_gap_audio(
                                gap_start=gap_start,
                                gap_end=gap_end,
                                gap_audio_path=gap_audio_path,
                                gap_media_path=gap_media_path
                            ):
                                self._render_gap_audio(
                                    gap_start, gap_end,
                                    gap_audio_path, gap_media_path
                                )
                                if not self._wav_ready(gap_audio_path):
                                    self._write_silence_wav(
                                        gap_audio_path,
                                        gap_end - gap_start
                                    )
                            audio_tasks.append((
                                f"Rendering media gap audio "
                                f"{tag}/{gap_count}...",
                                render_gap_audio
                            ))

                    step, cancelled = self._run_audio_tasks(
                        audio_tasks, step, total_steps
                    )
                    if cancelled:
                        self.export_cancelled.emit()
                        return

                    gap_tag = 0
                    line_audio_items: dict[str, dict] = {}

                    def append_gap_video(gap_range):
                        nonlocal step, gap_tag
                        if gap_range is None:
                            return
                        gap_start, gap_end = gap_range
                        gap_tag += 1
                        gap_audio_path = os.path.join(
                            tmp_dir, f"gap_audio_{gap_tag:05d}.wav"
                        )
                        if not self._wav_ready(gap_audio_path):
                            self._write_silence_wav(
                                gap_audio_path, gap_end - gap_start
                            )
                        audio_segments.append(gap_audio_path)
                        if static_video:
                            return

                        step += 1
                        self.progress_updated.emit(
                            step, total_steps,
                            f"Rendering media gap video {gap_tag}/{gap_count}..."
                        )
                        gap_path = os.path.join(
                            tmp_dir, f"gap_{gap_tag:05d}.{ext}"
                        )
                        if not self._file_ready(gap_path):
                            try:
                                rendered_gap = self._render_gap_video(
                                    gap_start, gap_end, gap_audio_path,
                                    gap_path, ext, video_info, artwork_path,
                                    tmp_dir, gap_tag, min_gap_sec
                                )
                            except Exception as exc:
                                raise RuntimeError(
                                    f"Media gap {gap_tag}/{gap_count} "
                                    f"({format_srt_time(gap_start)} → "
                                    f"{format_srt_time(gap_end)}): {exc}"
                                ) from exc
                            if not rendered_gap:
                                raise RuntimeError(
                                    f"Media gap {gap_tag}/{gap_count} "
                                    f"({format_srt_time(gap_start)} → "
                                    f"{format_srt_time(gap_end)}) could not "
                                    "be rendered."
                                )
                        segments.append(gap_path)
                        segment_durations.append(
                            self._wav_duration(gap_audio_path)
                        )

                    if include_media_between and 0 in gap_before:
                        append_gap_video(gap_before[0])

                    for row_idx, item in enumerate(items, start=1):
                        if self._cancelled:
                            self.export_cancelled.emit()
                            return

                        audio_path = os.path.join(
                            tmp_dir, f"line_{row_idx:05d}.wav"
                        )
                        if not self._wav_ready(audio_path):
                            continue

                        step_durations = self._line_step_durations(
                            item, sequence, line_media
                        )
                        if not step_durations:
                            continue
                        audio_segments.append(audio_path)
                        if static_video:
                            line_audio_items[audio_path] = item
                        else:
                            step += 1
                            self.progress_updated.emit(
                                step, total_steps,
                                f"Rendering video for line "
                                f"{row_idx}/{len(items)}..."
                            )
                            segment_path = os.path.join(
                                tmp_dir, f"line_{row_idx:05d}.{ext}"
                            )
                            if not self._file_ready(segment_path):
                                try:
                                    self._render_video_line(
                                        item, step_durations, audio_path,
                                        segment_path, ext,
                                        video_info, artwork_path, burn_subtitles,
                                        use_ass_styling, tmp_dir, row_idx
                                    )
                                except Exception as exc:
                                    raise RuntimeError(
                                        f"Line {item['source_index']} "
                                        f"({format_srt_time(item['start'])} → "
                                        f"{format_srt_time(item['end'])}): {exc}"
                                    ) from exc
                            segments.append(segment_path)
                            segment_durations.append(
                                self._wav_duration(audio_path)
                            )

                        if include_media_between:
                            if row_idx in gap_before:
                                append_gap_video(gap_before[row_idx])
                        elif row_idx < len(items) and line_pause_sec > 0:
                            pause_audio_path = os.path.join(
                                tmp_dir, f"line_{row_idx:05d}_pause.wav"
                            )
                            if not self._wav_ready(pause_audio_path):
                                self._write_silence_wav(
                                    pause_audio_path, line_pause_sec
                                )
                            audio_segments.append(pause_audio_path)
                            if not static_video:
                                pause_path = os.path.join(
                                    tmp_dir, f"line_{row_idx:05d}_pause.{ext}"
                                )
                                if not self._file_ready(pause_path):
                                    self._render_black_video(
                                        pause_path, line_pause_sec,
                                        video_info, ext, tmp_dir, artwork_path
                                    )
                                segments.append(pause_path)
                                segment_durations.append(
                                    self._wav_duration(pause_audio_path)
                                )

                    if include_media_between and gap_after_last is not None:
                        append_gap_video(gap_after_last)

                    if self._cancelled:
                        self.export_cancelled.emit()
                        return
                    if not audio_segments:
                        self.export_failed.emit(
                            "No audio segments were generated for "
                            f"concatenation.{self._cache_note()}"
                        )
                        return

                    audio_list_path = os.path.join(
                        tmp_dir, "concat_audio.txt"
                    )
                    if static_video:
                        total_duration = 0.0
                        subtitle_events: list[
                            tuple[dict, float, float]
                        ] = []
                        for segment_path in audio_segments:
                            segment_duration = self._wav_duration(
                                segment_path
                            )
                            if burn_subtitles:
                                line_item = line_audio_items.get(
                                    segment_path
                                )
                                if line_item is not None:
                                    subtitle_events.append((
                                        line_item,
                                        total_duration,
                                        segment_duration
                                    ))
                            total_duration += segment_duration
                        self._write_concat_audio_list(
                            audio_segments, audio_list_path
                        )
                        self.progress_updated.emit(
                            max(0, total_steps - 1), total_steps,
                            "Writing final media file..."
                        )
                        self._render_static_video_file(
                            audio_list_path,
                            self.target_path,
                            ext,
                            artwork_path,
                            total_duration,
                            tmp_dir,
                            burn_subtitles=burn_subtitles,
                            use_ass_styling=use_ass_styling,
                            subtitle_events=subtitle_events,
                        )
                        self.progress_updated.emit(
                            total_steps, total_steps,
                            "Final media file ready."
                        )
                    else:
                        if not segments:
                            self.export_failed.emit(
                                "No media segments were generated for "
                                f"concatenation.{self._cache_note()}"
                            )
                            return

                        if len(segments) != len(segment_durations):
                            raise RuntimeError(
                                "Media segment duration count does not match "
                                "segment count."
                            )
                        if len(audio_segments) != len(segment_durations):
                            raise RuntimeError(
                                "Audio segment count does not match video "
                                "segment count."
                            )
                        total_duration = sum(segment_durations)

                        self.progress_updated.emit(
                            max(0, total_steps - 1), total_steps,
                            "Writing final media file..."
                        )
                        video_list_path = os.path.join(
                            tmp_dir, "concat_video.txt"
                        )
                        self._write_concat_media_list(
                            segments, segment_durations, video_list_path
                        )
                        self._write_concat_audio_list(
                            audio_segments, audio_list_path
                        )

                        try:
                            self._mux_concat_media(
                                video_list_path,
                                audio_list_path,
                                self.target_path,
                                ext,
                                total_duration
                            )
                        except subprocess.CalledProcessError:
                            self.progress_updated.emit(
                                max(0, total_steps - 1), total_steps,
                                "Final mux failed; assembling in two passes..."
                            )
                            concat_video_path = os.path.join(
                                tmp_dir, f"concat_video.{ext}"
                            )
                            self._concat_media_segments(
                                segments, segment_durations, ext,
                                concat_video_path, tmp_dir
                            )
                            full_audio_path = os.path.join(
                                tmp_dir, "concat_audio.wav"
                            )
                            self._concat_wav_segments(
                                audio_segments,
                                ["-c:a", "pcm_s16le"],
                                full_audio_path,
                                tmp_dir
                            )
                            total_duration = self._wav_duration(full_audio_path)
                            self._mux_video_with_audio(
                                concat_video_path,
                                full_audio_path,
                                self.target_path,
                                ext,
                                total_duration
                            )
                        self.progress_updated.emit(
                            total_steps, total_steps,
                            "Final media file ready."
                        )
                else:
                    segments = []
                    gap_specs: list[tuple[int, float, float]] = []
                    if include_media_between:
                        gap_index = 0
                        if 0 in gap_before:
                            gap_index += 1
                            gap_specs.append(
                                (gap_index, *gap_before[0])
                            )
                        for row_idx in range(1, len(items) + 1):
                            if row_idx in gap_before:
                                gap_index += 1
                                gap_specs.append(
                                    (gap_index, *gap_before[row_idx])
                                )
                        if gap_after_last is not None:
                            gap_index += 1
                            gap_specs.append(
                                (gap_index, *gap_after_last)
                            )

                    gap_media_path = source_audio_path
                    line_media = source_audio_path or self.media_path
                    audio_tasks: list[tuple[str, object]] = []
                    for row_idx, item in enumerate(items, start=1):
                        segment_path = os.path.join(
                            tmp_dir, f"line_{row_idx:05d}.wav"
                        )
                        if self._wav_ready(segment_path):
                            audio_tasks.append((
                                f"Using cached line "
                                f"{row_idx}/{len(items)}...",
                                lambda: None
                            ))
                        else:
                            audio_tasks.append((
                                f"Rendering line "
                                f"{row_idx}/{len(items)}...",
                                functools.partial(
                                    self._render_single_line_file,
                                    item,
                                    sequence,
                                    ["-c:a", "pcm_s16le"],
                                    segment_path,
                                    line_media
                                )
                            ))
                    for tag, gap_start, gap_end in gap_specs:
                        gap_path = os.path.join(
                            tmp_dir, f"gap_{tag:05d}.wav"
                        )
                        if self._wav_ready(gap_path):
                            audio_tasks.append((
                                f"Using cached media gap "
                                f"{tag}/{gap_count}...",
                                lambda: None
                            ))
                        else:
                            audio_tasks.append((
                                f"Rendering media gap "
                                f"{tag}/{gap_count}...",
                                functools.partial(
                                    self._render_gap_audio,
                                    gap_start,
                                    gap_end,
                                    gap_path,
                                    gap_media_path
                                )
                            ))

                    step, cancelled = self._run_audio_tasks(
                        audio_tasks, step, total_steps
                    )
                    if cancelled:
                        self.export_cancelled.emit()
                        return

                    gap_tag = 0

                    def append_gap_audio(gap_range):
                        nonlocal gap_tag
                        if gap_range is None:
                            return
                        gap_tag += 1
                        segments.append(
                            os.path.join(
                                tmp_dir, f"gap_{gap_tag:05d}.wav"
                            )
                        )

                    if include_media_between and 0 in gap_before:
                        append_gap_audio(gap_before[0])

                    for row_idx, item in enumerate(items, start=1):
                        if self._cancelled:
                            self.export_cancelled.emit()
                            return
                        segment_path = os.path.join(
                            tmp_dir, f"line_{row_idx:05d}.wav"
                        )
                        if not self._wav_ready(segment_path):
                            continue
                        segments.append(segment_path)

                        if include_media_between:
                            if row_idx in gap_before:
                                append_gap_audio(gap_before[row_idx])
                        elif row_idx < len(items) and line_pause_sec > 0:
                            pause_path = os.path.join(
                                tmp_dir, f"line_{row_idx:05d}_pause.wav"
                            )
                            if not self._wav_ready(pause_path):
                                self._write_silence_wav(
                                    pause_path, line_pause_sec
                                )
                            segments.append(pause_path)

                    if include_media_between and gap_after_last is not None:
                        append_gap_audio(gap_after_last)

                    if self._cancelled:
                        self.export_cancelled.emit()
                        return
                    if not segments:
                        self.export_failed.emit(
                            "No audio segments were generated for "
                            f"concatenation.{self._cache_note()}"
                        )
                        return

                    self.progress_updated.emit(
                        total_steps, total_steps,
                        "Concatenating all lines with FFmpeg..."
                    )
                    self._concat_wav_segments(
                        segments, codec_args, self.target_path, tmp_dir
                    )

                if self._cancelled:
                    self.export_cancelled.emit()
                    return
                succeeded = True
                self.export_finished.emit(
                    f"Exported {len(items)} line(s) into:\n{self.target_path}"
                )

        except _ExportCancelled:
            self.export_cancelled.emit()
            return
        except FileNotFoundError as e:
            self.export_failed.emit(
                f"Required executable not found:\n{e}{self._cache_note()}"
            )
        except subprocess.CalledProcessError as e:
            err_detail = e.stderr.decode("utf-8", errors="ignore") if isinstance(e.stderr, bytes) else str(e)
            self.export_failed.emit(
                f"Command failed:\n{err_detail or e}{self._cache_note()}"
            )
        except Exception as e:
            self.export_failed.emit(f"{e}{self._cache_note()}")
        finally:
            if succeeded:
                shutil.rmtree(tmp_dir, ignore_errors=True)
                self._job_dir = ""
            else:
                self._clean_part_files(tmp_dir)
                try:
                    os.utime(tmp_dir, None)
                except OSError:
                    pass

    def _probe_video_info(self) -> dict | None:
        return probe_video_info(self.media_path)

    def _extract_cover_art(self, tmp_dir: str, stream_index: int = 0) -> str:
        if not self.media_path or not os.path.isfile(self.media_path):
            return ""
        path = os.path.join(tmp_dir, "cover_art.png")
        if self._file_ready(path):
            return path
        part_path = _partial_file_path(path)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-i", os.path.abspath(self.media_path),
            "-map", f"0:{max(0, int(stream_index))}",
            "-frames:v", "1",
            "-c:v", "png",
            part_path,
        ]
        try:
            subprocess.run(
                cmd,
                check=True,
                cwd=tmp_dir,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
            )
            os.replace(part_path, path)
        except (OSError, subprocess.CalledProcessError):
            try:
                if os.path.exists(part_path):
                    os.remove(part_path)
            except OSError:
                pass
            return ""
        if self._file_ready(path):
            return path
        return ""

    @staticmethod
    def _wav_duration(path: str) -> float:
        with wave.open(path, "rb") as handle:
            frame_rate = handle.getframerate()
            if frame_rate <= 0:
                return 0.0
            return handle.getnframes() / float(frame_rate)

    @staticmethod
    def _video_codec_args(ext: str) -> list[str]:
        if ext == "webm":
            return [
                "-c:v", "libvpx-vp9",
                "-crf", "32",
                "-b:v", "0",
                "-deadline", "realtime",
                "-cpu-used", "4",
                "-row-mt", "1",
                "-c:a", "libopus",
                "-b:a", "160k",
            ]
        args = [
            "-c:v", "libx264",
            "-preset", "veryfast",
            "-crf", "20",
            "-pix_fmt", "yuv420p",
            "-c:a", "aac",
            "-b:a", "192k",
        ]
        if ext == "mp4":
            args.extend(["-movflags", "+faststart"])
        return args

    @staticmethod
    def _audio_codec_args(ext: str) -> list[str]:
        if ext == "webm":
            return ["-c:a", "libopus", "-b:a", "160k"]
        return ["-c:a", "aac", "-b:a", "192k"]

    @staticmethod
    def _container_mux_args(ext: str) -> list[str]:
        if ext == "mp4":
            return ["-movflags", "+faststart"]
        return []

    def _mux_video_with_audio(
        self,
        video_path: str,
        audio_path: str,
        out_file: str,
        ext: str,
        duration: float
    ):
        part_file = _partial_file_path(out_file)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-i", video_path,
            "-i", audio_path,
            "-map", "0:v:0",
            "-map", "1:a:0",
            "-c:v", "copy",
            *self._audio_codec_args(ext),
            "-t", f"{duration:.6f}",
            *self._container_mux_args(ext),
            part_file,
        ]
        try:
            self._run_ffmpeg_with_progress(
                cmd,
                duration,
                "Writing final media file...",
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    @staticmethod
    def _ass_timestamp(seconds: float) -> str:
        centiseconds = int(round(max(0.0, seconds) * 100))
        hours, remainder = divmod(centiseconds, 360000)
        minutes, remainder = divmod(remainder, 6000)
        whole_seconds, centiseconds = divmod(remainder, 100)
        return f"{hours}:{minutes:02d}:{whole_seconds:02d}.{centiseconds:02d}"

    @staticmethod
    def _ass_escape(text: str) -> str:
        return (
            str(text)
            .replace("\\", "\\\\")
            .replace("{", "\\{")
            .replace("}", "\\}")
        )

    @staticmethod
    def _burn_item_text(item: dict) -> tuple[str, str]:
        original = re.sub(r"\s+", " ", str(item.get("text", ""))).strip()
        translation = re.sub(
            r"\s+", " ", str(item.get("translation", ""))
        ).strip()
        return original, translation

    def _write_burn_srt_events(
        self,
        events: list[tuple[dict, float, float]],
        path: str
    ) -> str:
        blocks: list[str] = []
        for item, start, duration in events:
            original, translation = self._burn_item_text(item)
            lines = [line for line in (original, translation) if line]
            if not lines:
                continue
            start_time = format_srt_time(max(0.0, start))
            end_time = format_srt_time(max(start + 0.05, start + duration))
            blocks.append(
                f"{len(blocks) + 1}\n"
                f"{start_time} --> {end_time}\n"
                + "\n".join(lines)
                + "\n"
            )
        if not blocks:
            return ""
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("\n".join(blocks))
        return path

    def _write_burn_srt(self, item: dict, duration: float, tmp_dir: str, tag: int) -> str:
        path = os.path.join(tmp_dir, f"burn_{tag:05d}.srt")
        return self._write_burn_srt_events([(item, 0.0, duration)], path)

    def _write_burn_ass_events(
        self,
        events: list[tuple[dict, float, float]],
        width: int,
        height: int,
        path: str
    ) -> str:
        dialogues: list[str] = []
        for item, start, duration in events:
            original, translation = self._burn_item_text(item)
            if not original and not translation:
                continue
            start_time = self._ass_timestamp(max(0.0, start))
            end_time = self._ass_timestamp(max(start + 0.05, start + duration))
            if original and translation:
                text = (
                    f"{self._ass_escape(original)}\\N"
                    "{\\rTranslation}"
                    f"{self._ass_escape(translation)}"
                )
                dialogues.append(
                    f"Dialogue: 0,{start_time},{end_time},Original,,0,0,0,,"
                    f"{text}\n"
                )
            elif original:
                dialogues.append(
                    f"Dialogue: 0,{start_time},{end_time},Original,,0,0,0,,"
                    f"{self._ass_escape(original)}\n"
                )
            elif translation:
                dialogues.append(
                    f"Dialogue: 0,{start_time},{end_time},Translation,,0,0,0,,"
                    f"{self._ass_escape(translation)}\n"
                )
        if not dialogues:
            return ""

        # libass uses a 288-unit vertical script space by default. The SRT
        # force_style path inherits that space, so using the video height here
        # made ASS text render much smaller at the same FontSize. Keep the same
        # 288-unit space and derive PlayResX from the frame aspect ratio so ASS
        # and SRT subtitle sizes and margins match visually.
        play_res_y = 288
        play_res_x = max(1, int(round(width * play_res_y / height)))
        # Font sizes and vertical margin are expressed in that 288-unit space
        # and therefore scale to pixels with the video height.
        font_size = max(18, int(height / 28))
        translation_size = max(16, int(font_size * 0.88))
        margin = max(20, int(height * 0.04))
        # Side margins also use script units; keep them proportional to the
        # aspect-corrected script width rather than raw output pixels.
        side_margin = max(10, int(play_res_x * 0.06))

        with open(path, "w", encoding="utf-8") as handle:
            handle.write(
                "[Script Info]\n"
                "ScriptType: v4.00+\n"
                f"PlayResX: {play_res_x}\n"
                f"PlayResY: {play_res_y}\n"
                "WrapStyle: 0\n"
                "ScaledBorderAndShadow: yes\n\n"
                "[V4+ Styles]\n"
                "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, "
                "OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, "
                "ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, "
                "Alignment, MarginL, MarginR, MarginV, Encoding\n"
                f"Style: Original,DejaVu Sans,{font_size},&H00FFFFFF,&H00FFFFFF,"
                "&H00000000,&H64000000,0,0,0,0,100,100,0,0,1,2,1,2,"
                f"{side_margin},{side_margin},{margin},1\n"
                f"Style: Translation,DejaVu Sans,{translation_size},&H0000FFFF,"
                "&H0000FFFF,&H00000000,&H64000000,0,-1,0,0,100,100,0,0,1,2,1,2,"
                f"{side_margin},{side_margin},{margin},1\n\n"
                "[Events]\n"
                "Format: Layer, Start, End, Style, Name, MarginL, MarginR, "
                "MarginV, Effect, Text\n"
            )
            handle.write("".join(dialogues))
        return path

    def _write_burn_ass(
        self,
        item: dict,
        duration: float,
        width: int,
        height: int,
        tmp_dir: str,
        tag: int
    ) -> str:
        path = os.path.join(tmp_dir, f"burn_{tag:05d}.ass")
        return self._write_burn_ass_events(
            [(item, 0.0, duration)], width, height, path
        )

    def _line_step_durations(
        self,
        item: dict,
        sequence: list[dict],
        media_path: str
    ) -> list[tuple[dict, float]]:
        """Returns effective (step, duration) pairs for one line."""
        has_media = bool(
            media_path and os.path.isfile(media_path)
        )
        result: list[tuple[dict, float]] = []
        for step in normalize_sequence_steps(sequence):
            step_type = step["type"]
            duration = 0.0
            if step_type == SEQUENCE_SILENCE:
                duration = step["duration_ms"] / 1000.0
            elif step_type == SEQUENCE_ORIGINAL:
                if not item.get("has_orig") or not has_media:
                    continue
                clip_duration = max(0.0, item["end"] - item["start"])
                duration = clip_duration / step["speed"]
            elif step_type == SEQUENCE_TRANSLATION:
                if not item.get("tts_wav"):
                    continue
                tts_duration = self._wav_duration(item["tts_wav"])
                duration = tts_duration / step["speed"]
            if duration > 0.001:
                result.append((step, duration))
        return result

    def _extract_frame(
        self,
        timestamp: float,
        tmp_dir: str,
        tag: int
    ) -> str:
        if not self.media_path or not os.path.isfile(self.media_path):
            return ""
        path = os.path.join(
            tmp_dir,
            f"frame_{tag:05d}_{int(round(max(0.0, timestamp) * 1000)):09d}.png"
        )
        if self._file_ready(path):
            return path
        part_path = _partial_file_path(path)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-ss", f"{max(0.0, timestamp):.3f}",
            "-i", os.path.abspath(self.media_path),
            "-frames:v", "1",
            "-c:v", "png",
            part_path,
        ]
        try:
            subprocess.run(
                cmd,
                check=True,
                cwd=tmp_dir,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
            )
            os.replace(part_path, path)
        except (OSError, subprocess.CalledProcessError):
            try:
                if os.path.exists(part_path):
                    os.remove(part_path)
            except OSError:
                pass
            return ""
        if self._file_ready(path):
            return path
        return ""

    def _render_video_line(
        self,
        item: dict,
        step_durations: list[tuple[dict, float]],
        audio_path: str,
        out_file: str,
        ext: str,
        video_info: dict | None,
        artwork_path: str,
        burn_subtitles: bool,
        use_ass_styling: bool,
        tmp_dir: str,
        tag: int
    ):
        """Builds one line video from sequence steps and the line audio."""
        steps = list(step_durations)
        duration = sum(step_duration for _step, step_duration in steps)
        if duration <= 0.01:
            raise RuntimeError("The generated audio segment is empty.")

        real_video = bool(
            video_info
            and not video_info.get("attached_pic")
            and self.media_path
            and os.path.isfile(self.media_path)
        )
        if real_video:
            width = int(video_info.get("width") or DEFAULT_VIDEO_WIDTH)
            height = int(video_info.get("height") or DEFAULT_VIDEO_HEIGHT)
            fps = float(video_info.get("fps") or DEFAULT_VIDEO_FPS)
        else:
            width = DEFAULT_VIDEO_WIDTH
            height = DEFAULT_VIDEO_HEIGHT
            fps = DEFAULT_VIDEO_FPS
        width = max(2, width - (width % 2))
        height = max(2, height - (height % 2))

        if burn_subtitles:
            if use_ass_styling:
                subtitle_filter = self._burn_filter_ass(
                    item, duration, width, height, tmp_dir, tag
                )
            else:
                subtitle_filter = self._burn_filter_srt(
                    item, duration, height, tmp_dir, tag
                )
        else:
            subtitle_filter = ""

        def still_timestamp(step_index: int) -> float:
            previous_original = None
            for idx in range(step_index - 1, -1, -1):
                if steps[idx][0]["type"] == SEQUENCE_ORIGINAL:
                    previous_original = idx
                    break
            if previous_original is not None:
                return max(0.0, float(item["end"]) - 0.04)
            next_original = None
            for idx in range(step_index, len(steps)):
                if steps[idx][0]["type"] == SEQUENCE_ORIGINAL:
                    next_original = idx
                    break
            if next_original is not None:
                return max(0.0, float(item["start"]) + 0.04)
            return max(0.0, float(item["start"]))

        def build_command(use_source: bool, output_path: str) -> list[str]:
            inputs: list[str] = []
            input_count = 0
            filter_parts: list[str] = []
            labels: list[str] = []

            for index, (step, step_duration) in enumerate(steps):
                label = f"[v{index}]"
                step_type = step["type"]
                use_clip = (
                    use_source
                    and real_video
                    and step_type == SEQUENCE_ORIGINAL
                )

                if use_clip:
                    clip_start = max(0.0, float(item["start"]))
                    clip_end = max(clip_start + 0.001, float(item["end"]))
                    speed = max(0.25, min(4.0, float(step.get("speed", 1.0))))
                    inputs.extend([
                        "-ss", f"{clip_start:.3f}",
                        "-t", f"{clip_end - clip_start:.3f}",
                        "-i", os.path.abspath(self.media_path),
                    ])
                    source_index = input_count
                    input_count += 1
                    filter_parts.append(
                        f"[{source_index}:v]"
                        f"setpts=(PTS-STARTPTS)/{speed:.6f},"
                        f"fps={fps:g},"
                        f"scale={width}:{height},"
                        "format=yuv420p,"
                        "tpad=stop_mode=clone:stop_duration=0.5,"
                        f"trim=duration={step_duration:.3f},"
                        f"setpts=PTS-STARTPTS{label}"
                    )
                else:
                    still_path = ""
                    if use_source and real_video:
                        still_path = self._extract_frame(
                            still_timestamp(index), tmp_dir, tag
                        )
                    if not still_path and artwork_path and os.path.isfile(artwork_path):
                        still_path = artwork_path

                    if still_path:
                        inputs.extend([
                            "-loop", "1",
                            "-framerate", f"{fps:g}",
                            "-i", os.path.abspath(still_path),
                        ])
                        source_index = input_count
                        input_count += 1
                        filter_parts.append(
                            f"[{source_index}:v]"
                            f"scale={width}:{height}:force_original_aspect_ratio=decrease,"
                            f"pad={width}:{height}:(ow-iw)/2:(oh-ih)/2:color=black,"
                            "setsar=1,"
                            f"fps={fps:g},"
                            "format=yuv420p,"
                            f"trim=duration={step_duration:.3f},"
                            f"setpts=PTS-STARTPTS{label}"
                        )
                    else:
                        inputs.extend([
                            "-f", "lavfi",
                            "-i",
                            f"color=c=black:s={width}x{height}:r={fps:g}:"
                            f"d={step_duration:.3f}",
                        ])
                        source_index = input_count
                        input_count += 1
                        filter_parts.append(
                            f"[{source_index}:v]"
                            f"fps={fps:g},"
                            "format=yuv420p,"
                            f"trim=duration={step_duration:.3f},"
                            f"setpts=PTS-STARTPTS{label}"
                        )

                labels.append(label)

            if len(labels) == 1:
                video_label = labels[0]
            else:
                video_label = "[vcat]"
                filter_parts.append(
                    f"{''.join(labels)}concat=n={len(labels)}:v=1:a=0{video_label}"
                )

            if subtitle_filter:
                output_label = "[vout]"
                filter_parts.append(
                    f"{video_label}{subtitle_filter}{output_label}"
                )
            else:
                output_label = video_label

            inputs.extend(["-i", audio_path])
            audio_index = input_count

            return [
                "ffmpeg", "-y", "-v", "error",
                *inputs,
                "-filter_complex", ";".join(filter_parts),
                "-map", output_label,
                "-map", f"{audio_index}:a",
                *self._video_codec_args(ext),
                "-t", f"{duration:.6f}",
                output_path,
            ]

        part_file = _partial_file_path(out_file)
        try:
            try:
                subprocess.run(
                    build_command(real_video, part_file),
                    check=True,
                    cwd=tmp_dir,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.PIPE,
                )
            except subprocess.CalledProcessError:
                if not real_video:
                    raise
                subprocess.run(
                    build_command(False, part_file),
                    check=True,
                    cwd=tmp_dir,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.PIPE,
                )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    def _burn_filter_ass(
        self,
        item: dict,
        duration: float,
        width: int,
        height: int,
        tmp_dir: str,
        tag: int
    ) -> str:
        ass_path = self._write_burn_ass(
            item, duration, width, height, tmp_dir, tag
        )
        if not ass_path:
            return ""
        return f"ass={os.path.basename(ass_path)}"

    @staticmethod
    def _srt_burn_style(height: int) -> str:
        font_size = max(18, int(height / 28))
        margin = max(20, int(height * 0.04))
        return (
            "FontName=DejaVu Sans,"
            f"FontSize={font_size},"
            "PrimaryColour=&H00FFFFFF,"
            "OutlineColour=&H00000000,"
            "BorderStyle=1,Outline=2,Shadow=1,Alignment=2,"
            f"MarginV={margin}"
        )

    def _burn_filter_srt(
        self,
        item: dict,
        duration: float,
        height: int,
        tmp_dir: str,
        tag: int
    ) -> str:
        srt_path = self._write_burn_srt(item, duration, tmp_dir, tag)
        if not srt_path:
            return ""
        style = self._srt_burn_style(height)
        return (
            f"subtitles={os.path.basename(srt_path)}:"
            f"force_style='{style}'"
        )

    def _timeline_burn_filter(
        self,
        events: list[tuple[dict, float, float]],
        width: int,
        height: int,
        tmp_dir: str,
        use_ass_styling: bool
    ) -> str:
        if not events:
            return ""
        if use_ass_styling:
            path = os.path.join(tmp_dir, "burn_timeline.ass")
            ass_path = self._write_burn_ass_events(
                events, width, height, path
            )
            return (
                f"ass={os.path.basename(ass_path)}" if ass_path else ""
            )
        path = os.path.join(tmp_dir, "burn_timeline.srt")
        srt_path = self._write_burn_srt_events(events, path)
        if not srt_path:
            return ""
        style = self._srt_burn_style(height)
        return (
            f"subtitles={os.path.basename(srt_path)}:"
            f"force_style='{style}'"
        )

    def _render_static_video_file(
        self,
        audio_list_path: str,
        out_file: str,
        ext: str,
        artwork_path: str,
        duration: float,
        tmp_dir: str,
        burn_subtitles: bool = False,
        use_ass_styling: bool = False,
        subtitle_events: list[tuple[dict, float, float]] | None = None
    ):
        width = DEFAULT_VIDEO_WIDTH - (DEFAULT_VIDEO_WIDTH % 2)
        height = DEFAULT_VIDEO_HEIGHT - (DEFAULT_VIDEO_HEIGHT % 2)
        fps = DEFAULT_VIDEO_FPS
        subtitle_filter = ""
        if burn_subtitles:
            subtitle_filter = self._timeline_burn_filter(
                subtitle_events or [],
                width,
                height,
                tmp_dir,
                use_ass_styling
            )

        if artwork_path and os.path.isfile(artwork_path):
            inputs = [
                "-loop", "1",
                "-framerate", f"{fps:g}",
                "-i", os.path.abspath(artwork_path),
            ]
            video_filter = (
                f"scale={width}:{height}:force_original_aspect_ratio=decrease,"
                f"pad={width}:{height}:(ow-iw)/2:(oh-ih)/2:color=black,"
                "setsar=1,"
                f"fps={fps:g},"
                "format=yuv420p"
            )
        else:
            inputs = [
                "-f", "lavfi",
                "-i",
                f"color=c=black:s={width}x{height}:r={fps:g}:"
                f"d={duration:.6f}",
            ]
            video_filter = f"fps={fps:g},format=yuv420p"
        if subtitle_filter:
            video_filter = f"{video_filter},{subtitle_filter}"

        part_file = _partial_file_path(out_file)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            *inputs,
            "-f", "concat", "-safe", "0",
            "-i", os.path.abspath(audio_list_path),
            "-map", "0:v:0",
            "-map", "1:a:0",
            "-vf", video_filter,
            *self._video_codec_args(ext),
            "-t", f"{duration:.6f}",
            part_file,
        ]
        try:
            self._run_ffmpeg_with_progress(
                cmd,
                duration,
                "Writing final media file...",
                cwd=tmp_dir,
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    def _render_black_video(
        self,
        out_file: str,
        duration: float,
        video_info: dict | None,
        ext: str,
        tmp_dir: str,
        artwork_path: str = ""
    ):
        real_video = bool(video_info and not video_info.get("attached_pic"))
        if real_video:
            width = int(video_info.get("width") or DEFAULT_VIDEO_WIDTH)
            height = int(video_info.get("height") or DEFAULT_VIDEO_HEIGHT)
            fps = float(video_info.get("fps") or DEFAULT_VIDEO_FPS)
        else:
            width = DEFAULT_VIDEO_WIDTH
            height = DEFAULT_VIDEO_HEIGHT
            fps = DEFAULT_VIDEO_FPS
        width = max(2, width - (width % 2))
        height = max(2, height - (height % 2))

        audio_args = [
            "-f", "lavfi",
            "-i", "anullsrc=r=44100:cl=stereo",
        ]

        part_file = _partial_file_path(out_file)
        if artwork_path and os.path.isfile(artwork_path):
            cmd = [
                "ffmpeg", "-y", "-v", "error",
                "-loop", "1",
                "-i", os.path.abspath(artwork_path),
                *audio_args,
                "-t", f"{duration:.3f}",
                "-vf",
                f"scale={width}:{height}:force_original_aspect_ratio=decrease,"
                f"pad={width}:{height}:(ow-iw)/2:(oh-ih)/2:color=black,"
                f"setsar=1,fps={fps:g},format=yuv420p",
                *self._video_codec_args(ext),
                part_file,
            ]
        else:
            cmd = [
                "ffmpeg", "-y", "-v", "error",
                "-f", "lavfi",
                "-i",
                f"color=c=black:s={width}x{height}:r={fps:g}:d={duration:.3f}",
                *audio_args,
                "-t", f"{duration:.3f}",
                "-vf", f"fps={fps:g},format=yuv420p",
                *self._video_codec_args(ext),
                part_file,
            ]

        try:
            subprocess.run(
                cmd,
                check=True,
                cwd=tmp_dir,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    @staticmethod
    def _write_concat_media_list(
        segment_paths: list[str],
        segment_durations: list[float],
        list_path: str
    ):
        if len(segment_paths) != len(segment_durations):
            raise RuntimeError(
                "Media segment duration count does not match segment count."
            )
        with open(list_path, "w", encoding="utf-8") as handle:
            for segment, duration in zip(segment_paths, segment_durations):
                safe_path = segment.replace("\\", "/").replace("'", "'\\''")
                handle.write(f"file '{safe_path}'\n")
                # Anchor each segment to the exact audio duration so
                # per-segment video frame rounding cannot accumulate.
                handle.write(f"duration {max(0.0, duration):.6f}\n")

    @staticmethod
    def _write_concat_audio_list(segment_paths: list[str], list_path: str):
        with open(list_path, "w", encoding="utf-8") as handle:
            for segment in segment_paths:
                safe_path = segment.replace("\\", "/").replace("'", "'\\''")
                handle.write(f"file '{safe_path}'\n")

    def _mux_concat_media(
        self,
        video_list_path: str,
        audio_list_path: str,
        out_file: str,
        ext: str,
        duration: float
    ):
        part_file = _partial_file_path(out_file)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-f", "concat", "-safe", "0",
            "-i", video_list_path,
            "-f", "concat", "-safe", "0",
            "-i", audio_list_path,
            "-map", "0:v:0",
            "-map", "1:a:0",
            "-c:v", "copy",
            *self._audio_codec_args(ext),
            "-t", f"{duration:.6f}",
            *self._container_mux_args(ext),
            part_file,
        ]
        try:
            self._run_ffmpeg_with_progress(
                cmd,
                duration,
                "Writing final media file...",
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    def _concat_media_segments(
        self,
        segment_paths: list[str],
        segment_durations: list[float],
        ext: str,
        out_file: str,
        tmp_dir: str
    ):
        list_path = os.path.join(tmp_dir, "concat_media.txt")
        self._write_concat_media_list(
            segment_paths, segment_durations, list_path
        )
        duration = sum(segment_durations)

        part_file = _partial_file_path(out_file)
        copy_cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-f", "concat", "-safe", "0",
            "-i", list_path,
            "-c", "copy",
            part_file,
        ]
        try:
            try:
                self._run_ffmpeg_with_progress(
                    copy_cmd,
                    duration,
                    "Assembling video...",
                    cwd=tmp_dir,
                )
                os.replace(part_file, out_file)
                return
            except subprocess.CalledProcessError:
                pass

            reencode_cmd = [
                "ffmpeg", "-y", "-v", "error",
                "-f", "concat", "-safe", "0",
                "-i", list_path,
                *self._video_codec_args(ext),
                part_file,
            ]
            self._run_ffmpeg_with_progress(
                reencode_cmd,
                duration,
                "Assembling video (re-encoding)...",
                cwd=tmp_dir,
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    def _extract_source_audio(
        self,
        tmp_dir: str,
        required: bool = True
    ) -> str:
        shared_path = self._source_audio_cache_path()
        if self._wav_ready(shared_path):
            _touch_cache_file(shared_path)
            return shared_path
        out_path = os.path.join(tmp_dir, "source_audio.wav")
        if self._wav_ready(out_path):
            try:
                os.replace(out_path, shared_path)
                _touch_cache_file(shared_path)
                return shared_path
            except OSError:
                return out_path
        part_path = _partial_file_path(out_path)
        try:
            if os.path.exists(part_path):
                os.remove(part_path)
        except OSError:
            pass
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-i", self.media_path,
            "-vn",
            "-map", "0:a:0",
            "-ac", "2",
            "-ar", "44100",
            "-c:a", "pcm_s16le",
            part_path,
        ]

        def remove_part():
            try:
                if os.path.exists(part_path):
                    os.remove(part_path)
            except OSError:
                pass

        stderr_file = tempfile.TemporaryFile()
        try:
            try:
                proc = subprocess.Popen(
                    cmd,
                    stdout=subprocess.DEVNULL,
                    stderr=stderr_file
                )
            except FileNotFoundError as exc:
                raise RuntimeError(
                    "Could not find 'ffmpeg' in system PATH."
                ) from exc

            while proc.poll() is None:
                if self._cancelled:
                    proc.terminate()
                    try:
                        proc.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
                    remove_part()
                    return ""
                time.sleep(0.1)

            if proc.returncode != 0:
                stderr_file.seek(0)
                detail = stderr_file.read().decode(
                    "utf-8", errors="ignore"
                ).strip()
                remove_part()
                if "matches no streams" in detail or "does not contain any stream" in detail:
                    if not required:
                        return ""
                    raise RuntimeError(
                        "This media file does not contain an audio track."
                    )
                raise RuntimeError(
                    "Could not extract source audio:\n\n"
                    + (detail[-2000:] or f"FFmpeg exit code {proc.returncode}")
                )
        finally:
            stderr_file.close()

        if not os.path.isfile(part_path) or os.path.getsize(part_path) == 0:
            remove_part()
            if not required:
                return ""
            raise RuntimeError(
                "The extracted source audio is empty. "
                "Does this media file contain an audio track?"
            )
        try:
            os.replace(part_path, shared_path)
            _touch_cache_file(shared_path)
            return shared_path
        except OSError:
            os.replace(part_path, out_path)
            return out_path

    @staticmethod
    def _gap_item(start: float, end: float) -> dict:
        return {
            "start": float(start),
            "end": float(end),
            "has_orig": end > start + 0.005,
            "text": "",
            "translation": "",
            "tts_wav": None,
        }

    def _render_gap_audio(
        self,
        start: float,
        end: float,
        out_file: str,
        media_path: str
    ) -> bool:
        duration = max(0.0, end - start)
        if duration <= 0.001:
            return False
        if media_path and os.path.isfile(media_path):
            self._render_single_line_file(
                self._gap_item(start, end),
                [{"type": SEQUENCE_ORIGINAL, "speed": 1.0}],
                ["-c:a", "pcm_s16le"],
                out_file,
                media_path,
            )
        else:
            self._write_silence_wav(out_file, duration)
        return os.path.isfile(out_file)

    def _render_gap_video(
        self,
        start: float,
        end: float,
        audio_path: str,
        out_file: str,
        ext: str,
        video_info: dict | None,
        artwork_path: str,
        tmp_dir: str,
        tag: int,
        min_gap_sec: float
    ) -> bool:
        duration = max(0.0, end - start)
        if duration <= min_gap_sec or not os.path.isfile(audio_path):
            return False
        self._render_video_line(
            self._gap_item(start, end),
            [({"type": SEQUENCE_ORIGINAL, "speed": 1.0}, duration)],
            audio_path,
            out_file,
            ext,
            video_info,
            artwork_path,
            False,
            False,
            tmp_dir,
            tag,
        )
        return os.path.isfile(out_file)

    def _render_single_line_file(
        self,
        item: dict,
        sequence: list[dict],
        codec_args: list[str],
        out_file: str,
        media_path: str
    ):
        sequence = normalize_sequence_steps(sequence)
        inputs: list[str] = []
        input_count = 0
        media_idx = -1
        tts_idx = -1
        media_duration = 0.0

        has_media = bool(media_path and os.path.isfile(media_path))
        if sequence_has_type(sequence, SEQUENCE_ORIGINAL) and item["has_orig"] and has_media:
            clip_start = max(0.0, float(item["start"]))
            media_duration = max(0.001, float(item["end"]) - clip_start)
            media_idx = input_count
            input_count += 1
            inputs.extend([
                "-ss", f"{clip_start:.6f}",
                "-t", f"{media_duration:.6f}",
                "-i", media_path,
            ])
        if sequence_has_type(sequence, SEQUENCE_TRANSLATION) and item["tts_wav"]:
            tts_idx = input_count
            input_count += 1
            inputs.extend(["-i", item["tts_wav"]])

        filter_parts: list[str] = []
        concat_labels: list[str] = []

        for step_i, step in enumerate(sequence):
            step_type = step["type"]
            if step_type == SEQUENCE_SILENCE:
                duration_sec = step["duration_ms"] / 1000.0
                if duration_sec <= 0:
                    continue
                lbl = f"[p{step_i}]"
                filter_parts.append(
                    f"anullsrc=r=44100:cl=stereo:d={duration_sec:.3f}{lbl}"
                )
                concat_labels.append(lbl)
            elif step_type == SEQUENCE_ORIGINAL and media_idx >= 0:
                lbl = f"[o{step_i}]"
                speed = step.get("speed", 1.0)
                duration_sec = media_duration / speed
                filter_parts.append(
                    f"[{media_idx}:a]atrim=start=0:end={media_duration:.6f},"
                    "aresample=44100,aformat=channel_layouts=stereo,"
                    "asetpts=PTS-STARTPTS"
                    f"{audio_speed_filter(speed, self._speed_engine)},"
                    "apad,"
                    f"atrim=duration={duration_sec:.6f},"
                    f"asetpts=PTS-STARTPTS{lbl}"
                )
                concat_labels.append(lbl)
            elif step_type == SEQUENCE_TRANSLATION and tts_idx >= 0:
                lbl = f"[t{step_i}]"
                speed = step.get("speed", 1.0)
                duration_sec = self._wav_duration(item["tts_wav"]) / speed
                filter_parts.append(
                    f"[{tts_idx}:a]aresample=44100,"
                    "aformat=channel_layouts=stereo,"
                    "asetpts=PTS-STARTPTS"
                    f"{audio_speed_filter(speed, self._speed_engine)},"
                    "apad,"
                    f"atrim=duration={duration_sec:.6f},"
                    f"asetpts=PTS-STARTPTS{lbl}"
                )
                concat_labels.append(lbl)

        if not concat_labels:
            return

        if len(concat_labels) == 1:
            final_label = concat_labels[0]
        else:
            final_label = "[outa]"
            filter_parts.append(
                f"{''.join(concat_labels)}concat=n={len(concat_labels)}:v=0:a=1{final_label}"
            )

        part_file = _partial_file_path(out_file)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            *inputs,
            "-filter_complex", ";".join(filter_parts),
            "-map", final_label,
            *codec_args,
            part_file
        ]
        try:
            subprocess.run(cmd, check=True)
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise

    @staticmethod
    def _write_silence_wav(path: str, duration_sec: float):
        part_path = _partial_file_path(path)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-f", "lavfi",
            "-i", "anullsrc=r=44100:cl=stereo",
            "-t", f"{duration_sec:.3f}",
            "-c:a", "pcm_s16le",
            part_path,
        ]
        try:
            subprocess.run(cmd, check=True)
            os.replace(part_path, path)
        except Exception:
            try:
                if os.path.exists(part_path):
                    os.remove(part_path)
            except OSError:
                pass
            raise

    def _concat_wav_segments(
        self,
        segment_paths: list[str],
        codec_args: list[str],
        out_file: str,
        tmp_dir: str,
        duration: float | None = None
    ):
        list_path = os.path.join(tmp_dir, "concat.txt")
        self._write_concat_audio_list(segment_paths, list_path)
        if duration is None:
            duration = sum(
                self._wav_duration(path)
                for path in segment_paths
                if os.path.isfile(path)
            )

        part_file = _partial_file_path(out_file)
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-f", "concat",
            "-safe", "0",
            "-i", list_path,
            *codec_args,
            part_file,
        ]
        try:
            self._run_ffmpeg_with_progress(
                cmd,
                duration,
                "Concatenating audio...",
            )
            os.replace(part_file, out_file)
        except Exception:
            try:
                if os.path.exists(part_file):
                    os.remove(part_file)
            except OSError:
                pass
            raise


# --- Line Sequence Editor Dialog ---

class LineSequenceDialog(QDialog):
    STEP_TYPES = [
        ("Original audio", SEQUENCE_ORIGINAL),
        ("Translation TTS", SEQUENCE_TRANSLATION),
        ("Silence", SEQUENCE_SILENCE),
    ]

    def __init__(
        self,
        steps: list[dict],
        saved_name: str = "",
        parent=None,
        subtitles: list[dict] | None = None,
        media_path: str = "",
        duration_sec: float = 0.0,
        translation_locale: str = "",
        tts_voice: str = "",
        tts_config: dict | None = None,
        selected_line_index: int = -1,
        speed_engine: str = ""
    ):
        super().__init__(parent)
        self.setWindowTitle("Edit Line Sequence")
        self.resize(680, 560)
        self._saved_name = saved_name.strip()
        self._subtitles = list(subtitles or [])
        self._media_path = media_path or ""
        self._duration_sec = float(duration_sec or 0.0)
        self._translation_locale = translation_locale
        self._tts_voice = tts_voice
        self._tts_config = dict(tts_config or {})
        self._selected_line_index = int(selected_line_index)
        self._rubberband_available = _ffmpeg_filter_available("rubberband")

        layout = QVBoxLayout(self)
        layout.setSpacing(8)

        self.name_label = QLabel("")
        self.name_label.setStyleSheet("font-weight: bold;")
        layout.addWidget(self.name_label)

        self.table = QTableWidget(0, 3)
        self.table.setHorizontalHeaderLabels(["Step", "Speed", "Silence"])
        self.table.horizontalHeader().setSectionResizeMode(
            0, QHeaderView.ResizeMode.Stretch
        )
        self.table.horizontalHeader().setSectionResizeMode(
            1, QHeaderView.ResizeMode.ResizeToContents
        )
        self.table.horizontalHeader().setSectionResizeMode(
            2, QHeaderView.ResizeMode.ResizeToContents
        )
        self.table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        apply_table_theme(self.table)
        layout.addWidget(self.table, stretch=1)

        buttons_row = QHBoxLayout()
        self.btn_add = QPushButton("Add Step")
        self.btn_remove = QPushButton("Remove")
        self.btn_up = QPushButton("Move Up")
        self.btn_down = QPushButton("Move Down")
        for button in (self.btn_add, self.btn_remove, self.btn_up, self.btn_down):
            buttons_row.addWidget(button)
        buttons_row.addStretch()
        layout.addLayout(buttons_row)

        save_row = QHBoxLayout()
        self.btn_preset = QPushButton("Load Preset...")
        self.btn_save = QPushButton("Save As...")
        self.btn_delete = QPushButton("Delete Saved")
        for button in (self.btn_preset, self.btn_save, self.btn_delete):
            save_row.addWidget(button)
        save_row.addStretch()
        layout.addLayout(save_row)

        self.summary_label = QLabel("")
        self.summary_label.setWordWrap(True)
        self.summary_label.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        layout.addWidget(self.summary_label)

        speed_group = QGroupBox("Speed Quality")
        speed_group_layout = QHBoxLayout(speed_group)
        speed_options = QWidget()
        speed_options_layout = QVBoxLayout(speed_options)
        speed_options_layout.setContentsMargins(0, 0, 0, 0)
        speed_options_layout.setSpacing(2)
        self.radio_speed_rubberband = QRadioButton(
            "High quality (Rubberband)"
        )
        self.radio_speed_atempo = QRadioButton("Fast (atempo)")
        self.radio_speed_rubberband.setToolTip(
            "FFmpeg Rubberband time-stretch. Slower, usually better quality "
            "for large speed changes."
        )
        self.radio_speed_atempo.setToolTip(
            "FFmpeg atempo. Faster processing, best for subtle speed changes."
        )
        if not self._rubberband_available:
            self.radio_speed_rubberband.setEnabled(False)
            self.radio_speed_rubberband.setToolTip(
                "Rubberband filter is not available in this FFmpeg build."
            )
        speed_options_layout.addWidget(self.radio_speed_rubberband)
        speed_options_layout.addWidget(self.radio_speed_atempo)
        speed_group_layout.addWidget(speed_options, 1)
        self.btn_test_speed = QPushButton("Test...")
        self.btn_test_speed.setToolTip(
            "Preview Rubberband and atempo at any playback speed."
        )
        speed_group_layout.addWidget(self.btn_test_speed)
        layout.addWidget(speed_group)
        self._apply_speed_engine_selection(speed_engine)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

        self.btn_add.clicked.connect(self._add_step)
        self.btn_remove.clicked.connect(self._remove_selected)
        self.btn_up.clicked.connect(lambda: self._move_selected(-1))
        self.btn_down.clicked.connect(lambda: self._move_selected(1))
        self.btn_preset.clicked.connect(self._load_preset)
        self.btn_save.clicked.connect(self._save_as)
        self.btn_delete.clicked.connect(self._delete_saved)
        self.btn_test_speed.clicked.connect(self._open_speed_preview)

        self._populate(normalize_sequence_steps(steps))
        self._update_name_label()

    def _selected_speed_engine(self) -> str:
        if (
            self.radio_speed_rubberband.isChecked()
            and self._rubberband_available
        ):
            return SPEED_ENGINE_RUBBERBAND
        return SPEED_ENGINE_ATEMPO

    def _apply_speed_engine_selection(self, engine: str):
        use_rubberband = resolve_speed_engine(engine) == SPEED_ENGINE_RUBBERBAND
        self.radio_speed_rubberband.setChecked(use_rubberband)
        self.radio_speed_atempo.setChecked(not use_rubberband)

    def _set_speed_engine_from_preview(self, engine: str):
        self._apply_speed_engine_selection(engine)

    def _open_speed_preview(self):
        dlg = AudioSpeedPreviewDialog(
            subtitles=self._subtitles,
            media_path=self._media_path,
            duration_sec=self._duration_sec,
            translation_locale=self._translation_locale,
            tts_voice=self._tts_voice,
            tts_config=self._tts_config,
            initial_line=self._selected_line_index,
            initial_speed=load_speed_preview_speed(),
            initial_engine=self._selected_speed_engine(),
            rubberband_available=self._rubberband_available,
            on_engine_changed=self._set_speed_engine_from_preview,
            parent=self,
        )
        dlg.exec()

    def _update_name_label(self):
        if self._saved_name:
            self.name_label.setText(f"Custom sequence: {self._saved_name}")
        else:
            self.name_label.setText("Unsaved custom sequence")
        self.btn_delete.setEnabled(bool(self._saved_name))

    def _populate(self, steps: list[dict]):
        self.table.setUpdatesEnabled(False)
        self.table.setRowCount(0)
        for step in normalize_sequence_steps(steps):
            row = self.table.rowCount()
            self.table.insertRow(row)

            combo = QComboBox()
            for label, value in self.STEP_TYPES:
                combo.addItem(label, value)
            index = combo.findData(step["type"])
            if index >= 0:
                combo.setCurrentIndex(index)
            self.table.setCellWidget(row, 0, combo)

            speed = QDoubleSpinBox()
            speed.setRange(0.25, 4.0)
            speed.setDecimals(2)
            speed.setSingleStep(0.05)
            speed.setSuffix("x")
            speed.setValue(float(step.get("speed", 1.0)))
            speed.setToolTip(
                "Playback speed for this step. Applies to audio and source video."
            )
            self.table.setCellWidget(row, 1, speed)

            silence = QSpinBox()
            silence.setRange(0, 30000)
            silence.setSingleStep(100)
            silence.setSuffix(" ms")
            silence.setValue(int(step.get("duration_ms", 1000)))
            silence.setToolTip("Silence duration for this step.")
            self.table.setCellWidget(row, 2, silence)

            combo.currentIndexChanged.connect(
                lambda _idx, r=row: self._update_row_state(r)
            )
            speed.valueChanged.connect(self._refresh_summary)
            silence.valueChanged.connect(self._refresh_summary)
            self._update_row_state(row, refresh=False)

        self.table.setUpdatesEnabled(True)
        self._refresh_summary()

    def _update_row_state(self, row: int, refresh: bool = True):
        combo = self.table.cellWidget(row, 0)
        speed = self.table.cellWidget(row, 1)
        silence = self.table.cellWidget(row, 2)
        if combo is None or speed is None or silence is None:
            return
        step_type = str(combo.currentData())
        is_silence = step_type == SEQUENCE_SILENCE
        speed.setEnabled(not is_silence)
        silence.setEnabled(is_silence)
        if refresh:
            self._refresh_summary()

    def _collect_steps(self) -> list[dict]:
        steps: list[dict] = []
        for row in range(self.table.rowCount()):
            combo = self.table.cellWidget(row, 0)
            speed = self.table.cellWidget(row, 1)
            silence = self.table.cellWidget(row, 2)
            if combo is None or speed is None or silence is None:
                continue
            step_type = str(combo.currentData())
            if step_type == SEQUENCE_SILENCE:
                steps.append({
                    "type": SEQUENCE_SILENCE,
                    "duration_ms": int(silence.value()),
                })
            else:
                steps.append({
                    "type": step_type,
                    "speed": float(speed.value()),
                })
        return normalize_sequence_steps(steps) if steps else []

    def _refresh_summary(self, *_args):
        steps = self._collect_steps()
        self.summary_label.setText(
            sequence_preview(steps) if steps else "Sequence is empty."
        )

    def _selected_row(self) -> int:
        row = self.table.currentRow()
        if row < 0 and self.table.rowCount() > 0:
            return 0
        return row

    def _add_step(self):
        steps = self._collect_steps()
        steps.append({"type": SEQUENCE_ORIGINAL, "speed": 1.0})
        self._populate(steps)
        self.table.selectRow(self.table.rowCount() - 1)

    def _remove_selected(self):
        row = self._selected_row()
        if row < 0:
            return
        steps = self._collect_steps()
        if row < len(steps):
            steps.pop(row)
        self._populate(steps)

    def _move_selected(self, offset: int):
        row = self._selected_row()
        if row < 0:
            return
        target = row + offset
        steps = self._collect_steps()
        if target < 0 or target >= len(steps):
            return
        steps[row], steps[target] = steps[target], steps[row]
        self._populate(steps)
        self.table.selectRow(target)

    def _load_preset(self):
        labels = [label for label, _steps in BUILTIN_SEQUENCES]
        label, ok = QInputDialog.getItem(
            self, "Load Preset", "Line sequence preset:", labels, 0, False
        )
        if not ok:
            return
        for preset_label, preset_steps in BUILTIN_SEQUENCES:
            if preset_label == label:
                self._saved_name = ""
                self._update_name_label()
                self._populate(normalize_sequence_steps(preset_steps))
                self._apply_speed_engine_selection(default_speed_engine())
                break

    def _save_as(self):
        steps = self._collect_steps()
        if not steps:
            QMessageBox.warning(self, "Empty Sequence", "Add at least one step.")
            return
        default_name = self._saved_name
        name, ok = QInputDialog.getText(
            self, "Save Line Sequence", "Sequence name:", text=default_name
        )
        if not ok:
            return
        name = name.strip()
        if not name:
            QMessageBox.warning(self, "Invalid Name", "Enter a sequence name.")
            return

        sequences = load_custom_sequences()
        if name in sequences and name != self._saved_name:
            confirm = QMessageBox.question(
                self,
                "Overwrite Sequence",
                f"A sequence named '{name}' already exists. Overwrite it?",
                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                QMessageBox.StandardButton.No,
            )
            if confirm != QMessageBox.StandardButton.Yes:
                return

        sequences[name] = {
            "steps": steps,
            "speed_engine": self._selected_speed_engine(),
        }
        save_custom_sequences(sequences)
        self._saved_name = name
        self._update_name_label()

    def _delete_saved(self):
        if not self._saved_name:
            return
        confirm = QMessageBox.question(
            self,
            "Delete Sequence",
            f"Delete saved sequence '{self._saved_name}'?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if confirm != QMessageBox.StandardButton.Yes:
            return
        sequences = load_custom_sequences()
        sequences.pop(self._saved_name, None)
        save_custom_sequences(sequences)
        self._saved_name = ""
        self._update_name_label()

    def get_sequence(self) -> list[dict]:
        return self._collect_steps()

    def get_speed_engine(self) -> str:
        return self._selected_speed_engine()

    def get_saved_name(self) -> str:
        return self._saved_name

    def accept(self):
        steps = self._collect_steps()
        if not steps:
            QMessageBox.warning(
                self, "Empty Sequence", "Add at least one sequence step."
            )
            return
        if self._saved_name:
            sequences = load_custom_sequences()
            sequences[self._saved_name] = {
                "steps": steps,
                "speed_engine": self._selected_speed_engine(),
            }
            save_custom_sequences(sequences)
        super().accept()


# --- Export Media Clips Options Dialog ---

class ExportMediaClipsDialog(QDialog):
    FORMATS = [
        ("WAV (PCM 16-bit, lossless)", "wav"),
        ("MP3 (192 kbps)", "mp3"),
        ("M4A / AAC (192 kbps)", "m4a"),
        ("MP4 Video (H.264 / AAC)", "mp4"),
        ("MKV Video (H.264 / AAC)", "mkv"),
        ("WebM Video (VP9 / Opus)", "webm"),
    ]

    def __init__(
        self,
        line_count: int,
        has_translations: bool,
        translation_locale: str = "",
        media_is_video: bool = False,
        tiny_gap_provider=None,
        subtitles: list[dict] | None = None,
        media_path: str = "",
        duration_sec: float = 0.0,
        selected_line_index: int = -1,
        parent=None
    ):
        super().__init__(parent)
        self.setWindowTitle("Export Media Clips")
        self.resize(760, 480)
        self._line_count = line_count
        self._translation_locale = translation_locale
        self._tiny_gap_provider = tiny_gap_provider
        self._subtitles = list(subtitles or [])
        self._media_path = media_path or ""
        self._duration_sec = float(duration_sec or 0.0)
        self._selected_line_index = int(selected_line_index)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        self.chk_concatenate = QCheckBox("Concatenate final clips into a single file")
        self.chk_concatenate.setChecked(False)
        self.chk_concatenate.setToolTip(
            "Checked: export one combined file. "
            "Unchecked: export one file per subtitle line."
        )

        self.chk_include_media = QCheckBox("Include media between lines")
        self.chk_include_media.setChecked(False)
        self.chk_include_media.setToolTip(
            "Include the original source media in the gaps between "
            "rendered subtitle-line clips."
        )

        self.chk_exclude_intro_outro = QCheckBox("Exclude intro & outro")
        self.chk_exclude_intro_outro.setChecked(False)
        self.chk_exclude_intro_outro.setToolTip(
            "When source media is included, omit the media before the "
            "first line and after the last line."
        )

        self.combo_sequence = QComboBox()
        self.combo_sequence.setSizeAdjustPolicy(
            QComboBox.SizeAdjustPolicy.AdjustToMinimumContentsLengthWithIcon
        )
        self.combo_sequence.setMinimumContentsLength(24)
        self._reload_sequence_combo()

        self.combo_voice = QComboBox()
        self._populate_voice_combo()

        self.spin_line_pause = QSpinBox()
        self.spin_line_pause.setRange(0, 30000)
        self.spin_line_pause.setSingleStep(100)
        self.spin_line_pause.setValue(1000)
        self.spin_line_pause.setSuffix(" ms")

        self.combo_format = QComboBox()
        for label, ext in self.FORMATS:
            self.combo_format.addItem(label, ext)
        default_ext = "mp4" if media_is_video else "mp3"
        self.combo_format.setCurrentIndex(
            max(0, self.combo_format.findData(default_ext))
        )

        self.spin_padding = QSpinBox()
        self.spin_padding.setRange(0, 5000)
        self.spin_padding.setSingleStep(25)
        self.spin_padding.setValue(200)
        self.spin_padding.setSuffix(" ms")
        self.spin_padding.setToolTip(
            "Maximum source-media context included before and after each line. "
            "With media between lines, this context is excluded from the gaps."
        )

        self.chk_prevent_overlap = QCheckBox(
            "Prevent overlapping original context"
        )
        self.chk_prevent_overlap.setChecked(True)
        self.chk_prevent_overlap.setToolTip(
            "When lines are close, split the available gap between them so "
            "source audio is not repeated. Uncheck to allow padded line clips "
            "to overlap and repeat context."
        )

        self.chk_burn_subtitles = QCheckBox("Burn subtitles into video")
        self.chk_burn_subtitles.setChecked(True)
        self.chk_burn_subtitles.setToolTip(
            "Burn original and translated subtitles into video exports."
        )

        self.chk_use_ass = QCheckBox("Use ASS for custom styling")
        self.chk_use_ass.setChecked(True)
        self.chk_use_ass.setToolTip(
            "Use distinct ASS styling for original and translated text. "
            "When disabled, use the previous uniform SRT styling."
        )

        voice_row = QWidget()
        voice_layout = QHBoxLayout(voice_row)
        voice_layout.setContentsMargins(0, 0, 0, 0)
        voice_layout.addWidget(self.combo_voice, 1)
        self.btn_configure_tts = QPushButton("Configure TTS...")
        self.btn_configure_tts.clicked.connect(self._configure_tts)
        voice_layout.addWidget(self.btn_configure_tts)

        self.info_label = QLabel("")
        self.info_label.setWordWrap(True)
        self.info_label.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )

        self.lbl_voice_status = QLabel("")
        self.lbl_voice_status.setWordWrap(True)
        self.lbl_voice_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )

        columns = QHBoxLayout()
        columns.setSpacing(12)
        left_column = QVBoxLayout()
        left_column.setSpacing(10)
        right_column = QVBoxLayout()
        right_column.setSpacing(10)

        concat_options = QWidget()
        concat_options_layout = QVBoxLayout(concat_options)
        concat_options_layout.setContentsMargins(22, 0, 0, 0)
        concat_options_layout.setSpacing(4)
        concat_options_layout.addWidget(self.chk_include_media)

        exclude_options = QWidget()
        exclude_options_layout = QVBoxLayout(exclude_options)
        exclude_options_layout.setContentsMargins(22, 0, 0, 0)
        exclude_options_layout.setSpacing(0)
        exclude_options_layout.addWidget(self.chk_exclude_intro_outro)
        concat_options_layout.addWidget(exclude_options)

        output_group = QGroupBox("Output")
        output_form = QFormLayout(output_group)
        output_form.setSpacing(8)
        output_form.addRow("", self.chk_concatenate)
        output_form.addRow("", concat_options)
        output_form.addRow("Media Format:", self.combo_format)
        output_form.addRow("Between-Line Pause:", self.spin_line_pause)
        left_column.addWidget(output_group)

        sequence_row = QWidget()
        sequence_row_layout = QHBoxLayout(sequence_row)
        sequence_row_layout.setContentsMargins(0, 0, 0, 0)
        sequence_row_layout.addWidget(self.combo_sequence, 1)
        self.btn_edit_sequence = QPushButton("Edit...")
        self.btn_edit_sequence.setToolTip(
            "Create, reorder, and save custom line sequences."
        )
        sequence_row_layout.addWidget(self.btn_edit_sequence)

        sequence_group = QGroupBox("Line Sequence")
        sequence_form = QFormLayout(sequence_group)
        sequence_form.setSpacing(8)
        sequence_form.addRow("Line Sequence:", sequence_row)
        sequence_form.addRow("TTS Voice:", voice_row)
        sequence_form.addRow("", self.lbl_voice_status)
        left_column.addWidget(sequence_group)

        context_group = QGroupBox("Original Context")
        context_form = QFormLayout(context_group)
        context_form.setSpacing(8)
        context_form.addRow("Context Margin (max):", self.spin_padding)
        context_form.addRow(self.chk_prevent_overlap)
        right_column.addWidget(context_group)

        self.video_group = QGroupBox("Video Subtitles")
        video_form = QFormLayout(self.video_group)
        video_form.setSpacing(8)
        video_form.addRow("", self.chk_burn_subtitles)
        video_form.addRow("", self.chk_use_ass)
        video_hint = QLabel("Applies to MP4, MKV, and WebM formats only.")
        video_hint.setWordWrap(True)
        video_hint.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        video_form.addRow("", video_hint)
        right_column.addWidget(self.video_group)

        left_column.addStretch()
        right_column.addStretch()
        columns.addLayout(left_column, 1)
        columns.addLayout(right_column, 1)

        self.buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.buttons.accepted.connect(self.accept)
        self.buttons.rejected.connect(self.reject)

        layout.addLayout(columns)
        layout.addWidget(self.info_label)
        layout.addWidget(self.buttons)

        self.chk_concatenate.toggled.connect(self._update_state)
        self.chk_include_media.toggled.connect(self._update_state)
        self.chk_exclude_intro_outro.toggled.connect(self._update_state)
        self.combo_sequence.currentIndexChanged.connect(self._update_state)
        self.btn_edit_sequence.clicked.connect(self._edit_sequence)
        self.combo_format.currentIndexChanged.connect(self._update_state)
        self.combo_voice.currentIndexChanged.connect(self._update_voice_status)
        self.chk_burn_subtitles.toggled.connect(self._update_state)
        self.chk_use_ass.toggled.connect(self._update_state)
        self.spin_line_pause.valueChanged.connect(self._update_state)

        self._update_state()
        self._update_voice_status()

    @staticmethod
    def _sequence_items() -> list[dict]:
        builtin_engine = default_speed_engine()
        items = [
            {
                "label": label,
                "steps": normalize_sequence_steps(steps),
                "speed_engine": builtin_engine,
                "custom": False,
                "name": "",
            }
            for label, steps in BUILTIN_SEQUENCES
        ]
        for name, definition in load_custom_sequences().items():
            items.append({
                "label": f"{name} (custom)",
                "steps": definition["steps"],
                "speed_engine": definition["speed_engine"],
                "custom": True,
                "name": name,
            })
        return items

    @staticmethod
    def _sequence_selection_key(data) -> tuple[str, str] | None:
        if not isinstance(data, dict):
            return None
        if not data.get("custom"):
            return ("builtin", str(data.get("label") or ""))
        name = str(data.get("name") or "")
        if name:
            return ("custom", name)
        return ("transient", "")

    def _reload_sequence_combo(
        self,
        select_name: str = "",
        transient_definition: dict | None = None,
        select_key: tuple[str, str] | None = None
    ):
        current = self.combo_sequence.currentData()
        if (
            select_key is None
            and not select_name
            and transient_definition is None
        ):
            select_key = self._sequence_selection_key(current)

        self.combo_sequence.blockSignals(True)
        self.combo_sequence.clear()
        for item in self._sequence_items():
            self.combo_sequence.addItem(item["label"], item)

        target_index = 0
        if transient_definition is not None:
            definition = normalize_sequence_definition(transient_definition)
            transient = {
                "label": "Custom Sequence (unsaved)",
                "steps": definition["steps"],
                "speed_engine": definition["speed_engine"],
                "custom": True,
                "name": "",
            }
            self.combo_sequence.addItem(transient["label"], transient)
            target_index = self.combo_sequence.count() - 1
        else:
            wanted_key = ("custom", select_name) if select_name else select_key
            if wanted_key:
                for index in range(self.combo_sequence.count()):
                    data = self.combo_sequence.itemData(index)
                    if self._sequence_selection_key(data) == wanted_key:
                        target_index = index
                        break

        self.combo_sequence.setCurrentIndex(target_index)
        self.combo_sequence.blockSignals(False)

    def _current_sequence_data(self) -> dict:
        data = self.combo_sequence.currentData()
        return data if isinstance(data, dict) else {}

    def _current_sequence(self) -> list[dict]:
        return normalize_sequence_steps(
            self._current_sequence_data().get("steps", [])
        )

    def _current_sequence_engine(self) -> str:
        return resolve_speed_engine(
            self._current_sequence_data().get("speed_engine", "")
        )

    def _edit_sequence(self):
        data = self._current_sequence_data()
        steps = normalize_sequence_steps(data.get("steps", []))
        saved_name = str(data.get("name") or "") if data.get("custom") else ""
        speed_engine = resolve_speed_engine(data.get("speed_engine", ""))

        previous_key = self._sequence_selection_key(data)
        previous_transient = (
            {"steps": steps, "speed_engine": speed_engine}
            if previous_key == ("transient", "")
            else None
        )

        dlg = LineSequenceDialog(
            steps,
            saved_name,
            self,
            subtitles=self._subtitles,
            media_path=self._media_path,
            duration_sec=self._duration_sec,
            translation_locale=self._translation_locale,
            tts_voice=str(self.combo_voice.currentData() or ""),
            tts_config=tts_settings_snapshot(),
            selected_line_index=self._selected_line_index,
            speed_engine=speed_engine,
        )
        result = dlg.exec()

        if result == QDialog.DialogCode.Accepted:
            saved_name = dlg.get_saved_name()
            if saved_name:
                self._reload_sequence_combo(select_name=saved_name)
            else:
                self._reload_sequence_combo(
                    transient_definition={
                        "steps": dlg.get_sequence(),
                        "speed_engine": dlg.get_speed_engine(),
                    }
                )
        else:
            # Save As and Delete Saved persist immediately. Refresh here so
            # those changes show up even when the editor is canceled, while
            # restoring the selection that was active before opening it.
            if previous_transient is not None:
                self._reload_sequence_combo(
                    transient_definition=previous_transient
                )
            else:
                self._reload_sequence_combo(select_key=previous_key)
        self._update_state()

    def _populate_voice_combo(self):
        previous = self.combo_voice.currentData()
        config = tts_settings_snapshot()
        self._tts_config = config

        if self._translation_locale:
            mapping_label = f"Locale mapping ({self._translation_locale})"
        else:
            mapping_label = "Locale mapping (target locale)"

        self.combo_voice.blockSignals(True)
        self.combo_voice.clear()
        self.combo_voice.addItem(mapping_label, "__mapped__")

        for voice_id, voice_label in OfflineTTSEngine.list_voices(config):
            self.combo_voice.addItem(voice_label, voice_id)

        if previous not in (None, "", "__mapped__"):
            index = self.combo_voice.findData(previous)
            if index >= 0:
                self.combo_voice.setCurrentIndex(index)
        self.combo_voice.blockSignals(False)
        self._update_voice_status()

    def _configure_tts(self):
        dlg = TTSSettingsDialog(self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            self._populate_voice_combo()
            self._update_state()

    def _update_voice_status(self, *_args):
        if not hasattr(self, "lbl_voice_status"):
            return
        config = tts_settings_snapshot()
        voices = OfflineTTSEngine.list_voices(config)
        labels = {voice_id: label for voice_id, label in voices}
        names = set(labels.keys())
        selected = str(self.combo_voice.currentData() or "")

        if selected == "__mapped__":
            locale = self._translation_locale
            if not locale:
                text = (
                    "Target locale is not set. Set it via File > Set Locales "
                    "before exporting TTS audio."
                )
            elif not is_proper_locale(locale):
                text = (
                    "Target locale must include a region or script "
                    "(for example en-US or tr-TR)."
                )
            else:
                mapping = config.get(f"{config['backend']}_locale_map", {})
                resolved = resolve_mapped_voice(locale, mapping, names)
                if resolved:
                    text = f"Resolved voice: {labels.get(resolved, resolved)}"
                else:
                    text = (
                        f"No voice mapped for '{locale}'. "
                        "Add a mapping in Settings > TTS."
                    )
        elif selected:
            text = f"Voice: {labels.get(selected, selected)}"
        else:
            text = "Select a voice."

        self.lbl_voice_status.setText(text)
        self.lbl_voice_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )

    def _update_state(self, *_args):
        mode = "concat" if self.chk_concatenate.isChecked() else "separate"
        steps = self._current_sequence()
        ext = str(self.combo_format.currentData())

        is_concat = mode == "concat"
        is_video = ext in VIDEO_EXPORT_FORMATS
        uses_tts = sequence_has_type(steps, SEQUENCE_TRANSLATION)
        uses_orig = sequence_has_type(steps, SEQUENCE_ORIGINAL)
        include_media = is_concat and self.chk_include_media.isChecked()
        exclude_intro_outro = (
            include_media and self.chk_exclude_intro_outro.isChecked()
        )

        self.chk_include_media.setEnabled(is_concat)
        self.chk_exclude_intro_outro.setEnabled(include_media)
        self.combo_voice.setEnabled(uses_tts)
        self.spin_line_pause.setEnabled(is_concat and not include_media)
        self.spin_padding.setEnabled(uses_orig or include_media)
        self.chk_prevent_overlap.setEnabled(uses_orig or include_media)
        self.video_group.setEnabled(is_video)
        self.chk_burn_subtitles.setEnabled(is_video)
        self.chk_use_ass.setEnabled(
            is_video and self.chk_burn_subtitles.isChecked()
        )

        ok_btn = self.buttons.button(QDialogButtonBox.StandardButton.Ok)
        pattern_preview = sequence_preview(steps)
        if is_video and self.chk_burn_subtitles.isChecked():
            video_note = (
                " with custom-styled burned subtitles"
                if self.chk_use_ass.isChecked()
                else " with burned subtitles"
            )
        else:
            video_note = ""

        if is_concat:
            if include_media:
                if exclude_intro_outro:
                    media_note = (
                        " + source media between lines "
                        "(intro/outro excluded)"
                    )
                else:
                    media_note = (
                        " + source media between lines "
                        "(intro/outro included)"
                    )
                lp_note = ""
            else:
                media_note = ""
                lp = self.spin_line_pause.value()
                lp_note = f" (+ {lp}ms between lines)" if lp > 0 else ""
            self.info_label.setText(
                f"[{pattern_preview}]{media_note}{lp_note} → "
                f"single .{ext} file ({self._line_count} lines){video_note}."
            )
            ok_btn.setText("Choose File and Export")
        else:
            self.info_label.setText(
                f"Per file: {pattern_preview} → {self._line_count} "
                f"separate .{ext} files{video_note}."
            )
            ok_btn.setText("Choose Folder and Export")

    def accept(self):
        ext = str(self.combo_format.currentData())
        if (
            self.chk_concatenate.isChecked()
            and self.chk_include_media.isChecked()
            and ext in VIDEO_EXPORT_FORMATS
            and self._tiny_gap_provider is not None
        ):
            try:
                tiny_gaps, min_gap_sec = self._tiny_gap_provider(
                    self._current_sequence(),
                    self.spin_padding.value(),
                    self.chk_exclude_intro_outro.isChecked(),
                    self.chk_prevent_overlap.isChecked()
                )
            except Exception:
                tiny_gaps, min_gap_sec = [], 0.0

            if tiny_gaps:
                details = []
                for gap in tiny_gaps[:5]:
                    if gap["kind"] == "intro":
                        label = "Intro"
                    elif gap["kind"] == "outro":
                        label = "Outro"
                    else:
                        label = f"After line {gap['after_line']}"
                    details.append(
                        f"{label}: {format_srt_time(gap['start'])} → "
                        f"{format_srt_time(gap['end'])} "
                        f"({gap['duration'] * 1000:.0f} ms)"
                    )
                if len(tiny_gaps) > 5:
                    details.append(f"...and {len(tiny_gaps) - 5} more.")

                box = QMessageBox(self)
                box.setWindowTitle("Media Gaps Too Short")
                box.setIcon(QMessageBox.Icon.Warning)
                box.setText(
                    f"{len(tiny_gaps)} media gap(s) are "
                    f"{min_gap_sec * 1000:.0f} ms or shorter and "
                    "will be skipped."
                )
                box.setInformativeText(
                    "\n".join(details)
                    + "\n\nContinue with these gaps skipped?"
                )
                continue_btn = box.addButton(
                    "Continue and Skip Gaps",
                    QMessageBox.ButtonRole.AcceptRole
                )
                back_btn = box.addButton(
                    "Back to Settings",
                    QMessageBox.ButtonRole.RejectRole
                )
                box.setDefaultButton(back_btn)
                box.exec()
                if box.clickedButton() is not continue_btn:
                    return
        super().accept()

    def get_options(self) -> dict:
        mode = "concat" if self.chk_concatenate.isChecked() else "separate"
        include_media = (
            mode == "concat" and self.chk_include_media.isChecked()
        )
        exclude_intro_outro = (
            include_media and self.chk_exclude_intro_outro.isChecked()
        )
        return {
            "mode": mode,
            "sequence": self._current_sequence(),
            "ext": str(self.combo_format.currentData()),
            "padding_ms": self.spin_padding.value(),
            "prevent_source_overlap": self.chk_prevent_overlap.isChecked(),
            "line_pause_ms": self.spin_line_pause.value(),
            "include_media_between": include_media,
            "exclude_intro_outro": exclude_intro_outro,
            "tts_locale": self._translation_locale,
            "tts_voice": str(self.combo_voice.currentData() or ""),
            "tts_config": tts_settings_snapshot(),
            "burn_subtitles": self.chk_burn_subtitles.isChecked(),
            "use_ass_styling": self.chk_use_ass.isChecked(),
            "speed_engine": self._current_sequence_engine(),
        }


# --- Audio Speed Preview ---

class SpeedPreviewWorker(QThread):
    preview_ready = pyqtSignal(str)
    preview_failed = pyqtSignal(str)

    def __init__(
        self,
        source_type: str,
        speed: float,
        engine: str,
        media_path: str = "",
        start_sec: float = 0.0,
        end_sec: float = 0.0,
        text: str = "",
        locale_code: str = "",
        voice_id: str = "",
        tts_config: dict | None = None,
        parent=None
    ):
        super().__init__(parent)
        self.source_type = source_type
        self.speed = min(4.0, max(0.25, float(speed)))
        self.engine = engine
        self.media_path = media_path
        self.start_sec = max(0.0, float(start_sec))
        self.end_sec = max(self.start_sec, float(end_sec))
        self.text = text
        self.locale_code = locale_code
        self.voice_id = voice_id
        self.tts_config = dict(tts_config or {})
        self._cancelled = False
        self.preview_dir = ""
        self.preview_path = ""

    def cancel(self):
        self._cancelled = True

    @staticmethod
    def _wav_duration(path: str) -> float:
        try:
            with wave.open(path, "rb") as handle:
                rate = handle.getframerate()
                if rate <= 0:
                    return 0.0
                return handle.getnframes() / float(rate)
        except (OSError, wave.Error):
            return 0.0

    def run(self):
        tmp_dir = tempfile.mkdtemp(prefix="speed_preview_")
        try:
            out_path = os.path.join(tmp_dir, "preview.wav")
            if self.source_type == "tts":
                if not str(self.text).strip():
                    raise RuntimeError(
                        "Select a line with translation text."
                    )
                raw_path = os.path.join(tmp_dir, "tts_raw.wav")
                OfflineTTSEngine.synthesize_to_wav(
                    text=self.text,
                    out_wav_path=raw_path,
                    locale_code=self.locale_code,
                    voice_id=self.voice_id,
                    config=self.tts_config,
                    normalize=False,
                )
                if self._cancelled:
                    shutil.rmtree(tmp_dir, ignore_errors=True)
                    return
                source_path = raw_path
                start = 0.0
                src_duration = self._wav_duration(raw_path)
            else:
                if not self.media_path or not os.path.isfile(self.media_path):
                    raise RuntimeError(
                        "Load a media file to preview original audio."
                    )
                source_path = self.media_path
                start = self.start_sec
                src_duration = self.end_sec - self.start_sec

            src_duration = min(
                max(src_duration, 0.05),
                SPEED_PREVIEW_MAX_SOURCE_SEC,
            )
            out_duration = src_duration / self.speed
            filters = ["aresample=44100", "aformat=channel_layouts=stereo"]
            speed_filter = audio_speed_filter(self.speed, self.engine)
            if speed_filter:
                filters.append(speed_filter.lstrip(","))
            filters.extend([
                "apad",
                f"atrim=duration={out_duration:.6f}",
                "asetpts=PTS-STARTPTS",
            ])
            cmd = [
                "ffmpeg", "-y", "-v", "error",
                "-ss", f"{start:.3f}",
                "-t", f"{src_duration:.3f}",
                "-i", os.path.abspath(source_path),
                "-vn",
                "-af", ",".join(filters),
                "-c:a", "pcm_s16le",
                out_path,
            ]
            result = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
            )
            if self._cancelled:
                shutil.rmtree(tmp_dir, ignore_errors=True)
                return
            if result.returncode != 0:
                detail = (result.stderr or "").strip()[-1500:]
                raise RuntimeError(
                    "Could not render speed preview."
                    + (f"\n\n{detail}" if detail else "")
                )
            if not os.path.isfile(out_path) or os.path.getsize(out_path) == 0:
                raise RuntimeError("The speed preview audio is empty.")
            self.preview_dir = tmp_dir
            self.preview_path = out_path
            self.preview_ready.emit(out_path)
        except Exception as exc:
            shutil.rmtree(tmp_dir, ignore_errors=True)
            if not self._cancelled:
                self.preview_failed.emit(str(exc))


class AudioSpeedPreviewDialog(QDialog):
    def __init__(
        self,
        subtitles: list[dict],
        media_path: str,
        duration_sec: float,
        translation_locale: str,
        tts_voice: str,
        tts_config: dict,
        initial_line: int,
        initial_speed: float,
        initial_engine: str,
        rubberband_available: bool,
        on_engine_changed=None,
        parent=None
    ):
        super().__init__(parent)
        self.setWindowTitle("Audio Speed Preview")
        self.resize(660, 640)
        self._subtitles = list(subtitles or [])
        self._media_path = media_path or ""
        self._duration_sec = float(duration_sec or 0.0)
        self._translation_locale = translation_locale
        self._tts_voice = tts_voice
        self._tts_config = dict(tts_config or {})
        self._rubberband_available = bool(rubberband_available)
        self._on_engine_changed = on_engine_changed
        self._closing = False
        self._preview_worker: SpeedPreviewWorker | None = None
        self._preview_workers: set[SpeedPreviewWorker] = set()
        self._preview_generation = 0
        self._preview_dir = ""
        self._preview_path = ""
        self._preview_key = None
        self._pending_key = None
        self._preview_description = ""

        self._has_media = bool(
            self._media_path and os.path.isfile(self._media_path)
        )
        self._has_any_translation = any(
            str(sub.get("translation", "")).strip()
            for sub in self._subtitles
        )

        self._player = QMediaPlayer(self)
        self._audio = QAudioOutput(self)
        self._player.setAudioOutput(self._audio)
        self._player.mediaStatusChanged.connect(
            self._on_media_status_changed
        )
        self._player.errorOccurred.connect(self._on_player_error)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        source_group = QGroupBox("Sample")
        source_layout = QHBoxLayout(source_group)
        self.radio_original = QRadioButton("Original media")
        self.radio_tts = QRadioButton("Translation TTS")
        source_layout.addWidget(self.radio_original)
        source_layout.addWidget(self.radio_tts)
        source_layout.addStretch()
        layout.addWidget(source_group)

        self.radio_original.setEnabled(self._has_media)
        self.radio_tts.setEnabled(self._has_any_translation)
        if self._has_media:
            self.radio_original.setChecked(True)
        elif self._has_any_translation:
            self.radio_tts.setChecked(True)
        else:
            self.radio_original.setChecked(True)

        line_group = QGroupBox("Line")
        line_layout = QVBoxLayout(line_group)
        self.edit_filter = QLineEdit()
        self.edit_filter.setPlaceholderText("Filter lines...")
        line_layout.addWidget(self.edit_filter)

        self.list_lines = QListWidget()
        self.list_lines.setMinimumHeight(170)
        line_layout.addWidget(self.list_lines, 1)

        self.lbl_line_details = QLabel("")
        self.lbl_line_details.setWordWrap(True)
        self.lbl_line_details.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        line_layout.addWidget(self.lbl_line_details)

        for idx, sub in enumerate(self._subtitles):
            start = float(sub.get("start", 0.0) or 0.0)
            text = re.sub(r"\s+", " ", str(sub.get("text", ""))).strip()
            snippet = text[:90] + ("…" if len(text) > 90 else "")
            label = f"{idx + 1}. {format_display_time(start)}  {snippet}"
            item = QListWidgetItem(label)
            item.setData(Qt.ItemDataRole.UserRole, idx)
            translation = re.sub(
                r"\s+", " ", str(sub.get("translation", ""))
            ).strip()
            if translation:
                item.setToolTip(translation)
            self.list_lines.addItem(item)

        if self._subtitles:
            target = (
                initial_line
                if 0 <= initial_line < len(self._subtitles)
                else 0
            )
            self.list_lines.setCurrentRow(target)

        layout.addWidget(line_group, 1)

        settings_group = QGroupBox("Preview Settings")
        settings_layout = QVBoxLayout(settings_group)
        settings_layout.setSpacing(8)

        speed_row = QHBoxLayout()
        speed_row.addWidget(QLabel("Speed:"))
        self.spin_speed = QDoubleSpinBox()
        self.spin_speed.setRange(0.25, 4.0)
        self.spin_speed.setDecimals(2)
        self.spin_speed.setSingleStep(0.05)
        self.spin_speed.setSuffix("x")
        self.spin_speed.setValue(
            min(4.0, max(0.25, float(initial_speed)))
        )
        speed_row.addWidget(self.spin_speed)
        for label, value in (("0.5x", 0.5), ("1x", 1.0), ("2x", 2.0)):
            quick_btn = QPushButton(label)
            quick_btn.setFixedWidth(46)
            quick_btn.clicked.connect(
                lambda _checked=False, v=value: self.spin_speed.setValue(v)
            )
            speed_row.addWidget(quick_btn)
        speed_row.addStretch()
        settings_layout.addLayout(speed_row)

        self.radio_rubberband = QRadioButton(
            "High quality (Rubberband)"
        )
        self.radio_atempo = QRadioButton("Fast (atempo)")
        if not self._rubberband_available:
            self.radio_rubberband.setEnabled(False)
            self.radio_rubberband.setToolTip(
                "Rubberband filter is not available in this FFmpeg build."
            )
        use_rubberband = (
            initial_engine == SPEED_ENGINE_RUBBERBAND
            and self._rubberband_available
        )
        self.radio_rubberband.setChecked(use_rubberband)
        self.radio_atempo.setChecked(not use_rubberband)
        settings_layout.addWidget(self.radio_rubberband)
        settings_layout.addWidget(self.radio_atempo)

        playback_row = QHBoxLayout()
        self.btn_play = QPushButton("▶ Play")
        self.btn_stop = QPushButton("■ Stop")
        self.chk_loop = QCheckBox("Loop")
        playback_row.addWidget(self.btn_play)
        playback_row.addWidget(self.btn_stop)
        playback_row.addWidget(self.chk_loop)
        playback_row.addStretch()
        settings_layout.addLayout(playback_row)

        self.lbl_status = QLabel("")
        self.lbl_status.setWordWrap(True)
        self.lbl_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        settings_layout.addWidget(self.lbl_status)
        layout.addWidget(settings_group)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Close
        )
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

        self.edit_filter.textChanged.connect(self._filter_lines)
        self.list_lines.itemSelectionChanged.connect(
            self._on_line_selection_changed
        )
        self.radio_original.toggled.connect(self._on_source_toggled)
        self.radio_tts.toggled.connect(self._on_source_toggled)
        self.spin_speed.valueChanged.connect(self._on_speed_changed)
        self.radio_rubberband.toggled.connect(self._on_engine_toggled)
        self.radio_atempo.toggled.connect(self._on_engine_toggled)
        self.btn_play.clicked.connect(self._start_preview)
        self.btn_stop.clicked.connect(self._stop_preview)

        self._update_line_details()
        self._update_controls_status(reset_status=True)

    def _source_type(self) -> str:
        return "original" if self.radio_original.isChecked() else "tts"

    def _selected_engine(self) -> str:
        if (
            self.radio_rubberband.isChecked()
            and self._rubberband_available
        ):
            return SPEED_ENGINE_RUBBERBAND
        return SPEED_ENGINE_ATEMPO

    def _selected_line_index(self) -> int:
        item = self.list_lines.currentItem()
        if item is None:
            return -1
        value = item.data(Qt.ItemDataRole.UserRole)
        try:
            return int(value)
        except (TypeError, ValueError):
            return -1

    def _selected_subtitle(self) -> dict | None:
        idx = self._selected_line_index()
        if 0 <= idx < len(self._subtitles):
            return self._subtitles[idx]
        return None

    def _filter_lines(self, text: str):
        needle = str(text or "").strip().lower()
        for idx, item in enumerate(self._iter_line_items()):
            if not needle:
                item.setHidden(False)
                continue
            sub = self._subtitles[idx] if idx < len(self._subtitles) else {}
            haystack = " ".join((
                str(idx + 1),
                format_display_time(float(sub.get("start", 0.0) or 0.0)),
                str(sub.get("text", "")),
                str(sub.get("translation", "")),
            )).lower()
            item.setHidden(needle not in haystack)

    def _iter_line_items(self):
        for row in range(self.list_lines.count()):
            yield self.list_lines.item(row)

    def _on_line_selection_changed(self):
        self._invalidate_preview()
        self._update_line_details()
        self._update_controls_status(reset_status=True)

    def _update_line_details(self):
        if not self._subtitles:
            self.lbl_line_details.setText(
                "No subtitle lines loaded. Original preview uses the first "
                "few seconds of the loaded media."
            )
            return
        sub = self._selected_subtitle()
        if sub is None:
            self.lbl_line_details.setText("No line selected.")
            return
        original = re.sub(r"\s+", " ", str(sub.get("text", ""))).strip()
        translation = re.sub(
            r"\s+", " ", str(sub.get("translation", ""))
        ).strip()
        parts = []
        if original:
            parts.append(f"Original: {original}")
        if translation:
            parts.append(f"Translation: {translation}")
        self.lbl_line_details.setText(
            "\n".join(parts) if parts else "(empty line)"
        )

    def _preview_validation_error(self) -> str:
        if self._source_type() == "original":
            if not self._has_media:
                return "Load a media file to preview original audio."
            if self._subtitles and self._selected_line_index() < 0:
                return "Select a subtitle line to preview."
            return ""
        if not self._has_any_translation:
            return "No translations are available to preview."
        sub = self._selected_subtitle()
        if sub is None:
            return "Select a subtitle line with translation text."
        if not str(sub.get("translation", "")).strip():
            return "The selected line has no translation text."
        return ""

    def _update_controls_status(
        self,
        reset_status: bool = True,
        status_text: str = ""
    ):
        error = self._preview_validation_error()
        worker_running = (
            self._preview_worker is not None
            and self._preview_worker.isRunning()
        )
        if error:
            self.btn_play.setEnabled(False)
            if reset_status:
                self.lbl_status.setText(error)
        elif worker_running:
            self.btn_play.setEnabled(False)
        else:
            self.btn_play.setEnabled(True)
            if reset_status:
                self.lbl_status.setText(status_text or "Ready.")

    def _invalidate_preview(self, reset_status: bool = True):
        self._preview_generation += 1
        self._player.stop()
        worker = self._preview_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
        self._preview_worker = None
        self._pending_key = None
        self._clear_preview_file()
        self._preview_key = None
        if reset_status:
            self._update_controls_status(reset_status=True)

    def _clear_preview_file(self):
        directory = self._preview_dir
        self._preview_dir = ""
        self._preview_path = ""
        if directory:
            shutil.rmtree(directory, ignore_errors=True)

    def _on_source_toggled(self, checked: bool):
        if not checked:
            return
        self._invalidate_preview()
        self._update_line_details()
        self._update_controls_status(reset_status=True)

    def _on_speed_changed(self, value: float):
        save_speed_preview_speed(value)
        self._invalidate_preview()

    def _on_engine_toggled(self, checked: bool):
        if not checked:
            return
        engine = self._selected_engine()
        if self._on_engine_changed is not None:
            self._on_engine_changed(engine)
        self._invalidate_preview()

    def _describe_preview(
        self,
        source: str,
        line_idx: int,
        engine: str,
        speed: float
    ) -> str:
        engine_label = (
            "Rubberband" if engine == SPEED_ENGINE_RUBBERBAND else "atempo"
        )
        source_label = (
            "Original media" if source == "original" else "Translation TTS"
        )
        line_label = (
            f"Line {line_idx + 1}" if line_idx >= 0 else "Media start"
        )
        return (
            f"{engine_label} · {speed:.2f}x · {line_label} · {source_label}"
        )

    def _start_preview(self):
        if (
            self._preview_worker is not None
            and self._preview_worker.isRunning()
        ):
            return
        error = self._preview_validation_error()
        if error:
            self.lbl_status.setText(error)
            self.btn_play.setEnabled(False)
            return

        source = self._source_type()
        line_idx = self._selected_line_index()
        speed = float(self.spin_speed.value())
        engine = self._selected_engine()
        sub = self._selected_subtitle()

        if source == "original":
            if sub is not None:
                start = max(0.0, float(sub.get("start", 0.0) or 0.0))
                end = max(start, float(sub.get("end", start) or start))
                if self._duration_sec > 0:
                    end = min(end, self._duration_sec)
                    start = min(
                        start,
                        max(0.0, self._duration_sec - 0.05)
                    )
                if end <= start:
                    remaining = (
                        self._duration_sec - start
                        if self._duration_sec > 0
                        else SPEED_PREVIEW_MAX_SOURCE_SEC
                    )
                    end = start + min(
                        SPEED_PREVIEW_MAX_SOURCE_SEC,
                        max(0.05, remaining)
                    )
            else:
                start = 0.0
                end = SPEED_PREVIEW_MAX_SOURCE_SEC
                if self._duration_sec > 0:
                    end = min(end, self._duration_sec)
            preview_text = ""
        else:
            start = 0.0
            end = 0.0
            preview_text = (
                str(sub.get("translation", "")).strip()
                if sub is not None else ""
            )

        key = (
            source,
            line_idx,
            round(speed, 4),
            engine,
            round(start, 4),
            round(end, 4),
            preview_text,
            self._translation_locale,
            self._tts_voice,
            json.dumps(
                self._tts_config, sort_keys=True, default=str
            ),
        )
        if (
            key == self._preview_key
            and self._preview_path
            and os.path.isfile(self._preview_path)
        ):
            self._play_current_preview()
            return

        self._invalidate_preview(reset_status=False)
        self._pending_key = key
        worker = SpeedPreviewWorker(
            source_type=source,
            speed=speed,
            engine=engine,
            media_path=self._media_path,
            start_sec=start,
            end_sec=end,
            text=preview_text,
            locale_code=self._translation_locale,
            voice_id=self._tts_voice,
            tts_config=self._tts_config,
            parent=self,
        )
        self._preview_worker = worker
        self._preview_workers.add(worker)
        generation = self._preview_generation
        worker.preview_ready.connect(
            lambda path, g=generation, w=worker: self._on_preview_ready(
                g, w, path
            )
        )
        worker.preview_failed.connect(
            lambda message, g=generation: self._on_preview_failed(
                g, message
            )
        )
        worker.finished.connect(
            lambda w=worker: self._on_preview_worker_finished(w)
        )
        self._preview_description = self._describe_preview(
            source, line_idx, engine, speed
        )
        self.btn_play.setEnabled(False)
        self.btn_stop.setEnabled(True)
        self.lbl_status.setText("Preparing preview...")
        worker.start()

    def _on_preview_ready(
        self,
        generation: int,
        worker: SpeedPreviewWorker,
        path: str
    ):
        if (
            generation != self._preview_generation
            or self._preview_worker is not worker
        ):
            if worker.preview_dir:
                shutil.rmtree(worker.preview_dir, ignore_errors=True)
            return
        self._preview_key = self._pending_key
        self._preview_path = path
        self._preview_dir = worker.preview_dir
        self._play_current_preview()

    def _play_current_preview(self):
        if not self._preview_path or not os.path.isfile(self._preview_path):
            self.lbl_status.setText("Preview file is missing.")
            return
        self._player.stop()
        self._player.setSource(QUrl.fromLocalFile(self._preview_path))
        self._player.play()
        self.btn_play.setEnabled(True)
        self.btn_stop.setEnabled(True)
        self.lbl_status.setText(
            f"Playing {self._preview_description}"
        )

    def _on_preview_failed(self, generation: int, message: str):
        if generation != self._preview_generation:
            return
        self.lbl_status.setText(message)
        self.btn_play.setEnabled(True)
        self.btn_stop.setEnabled(False)

    def _on_preview_worker_finished(self, worker: SpeedPreviewWorker):
        self._preview_workers.discard(worker)
        if self._preview_worker is worker:
            self._preview_worker = None
        worker.deleteLater()
        if not self._closing:
            self._update_controls_status(reset_status=False)

    def _on_media_status_changed(self, status):
        if status == QMediaPlayer.MediaStatus.EndOfMedia:
            if self.chk_loop.isChecked():
                self._player.setPosition(0)
                self._player.play()
            else:
                self.lbl_status.setText("Preview finished.")

    def _on_player_error(self, _error, message: str):
        if message and not self._closing:
            self.lbl_status.setText(f"Playback error: {message}")

    def _stop_preview(self):
        self._preview_generation += 1
        self._player.stop()
        worker = self._preview_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
        self._preview_worker = None
        self._pending_key = None
        self.btn_stop.setEnabled(False)
        self.lbl_status.setText("Preview stopped.")
        self._update_controls_status(reset_status=False)

    def done(self, result):
        self._closing = True
        self._preview_generation += 1
        self._player.stop()
        worker = self._preview_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
        for active_worker in list(self._preview_workers):
            active_worker.cancel()
        for active_worker in list(self._preview_workers):
            try:
                active_worker.wait(30000)
            except Exception:
                pass
        self._preview_workers.clear()
        self._preview_worker = None
        self._clear_preview_file()
        super().done(result)


# --- TTS Settings & Preview ---

class TTSPreviewWorker(QThread):
    preview_ready = pyqtSignal(str)
    preview_failed = pyqtSignal(str)

    def __init__(self, text: str, config: dict, parent=None):
        super().__init__(parent)
        self.text = text
        self.config = dict(config)
        self._cancelled = False
        self.preview_path = ""

    def cancel(self):
        self._cancelled = True

    @staticmethod
    def _remove(path: str):
        try:
            if path and os.path.exists(path):
                os.remove(path)
        except OSError:
            pass

    def run(self):
        fd, path = tempfile.mkstemp(prefix="sub_editor_tts_", suffix=".wav")
        os.close(fd)
        self.preview_path = path
        try:
            if self._cancelled:
                self._remove(path)
                return
            OfflineTTSEngine.synthesize_to_wav(
                text=self.text,
                out_wav_path=path,
                locale_code=str(self.config.get("preview_locale") or ""),
                voice_id=str(self.config.get("preview_voice") or ""),
                config=self.config,
            )
            if self._cancelled:
                self._remove(path)
                return
            self.preview_ready.emit(path)
        except Exception as exc:
            self._remove(path)
            if not self._cancelled:
                self.preview_failed.emit(str(exc))


class TTSSettingsDialog(QDialog):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("TTS Settings")
        self.resize(820, 860)

        self._config = tts_settings_snapshot()
        self._maps: dict[str, dict[str, str]] = {
            TTS_BACKEND_SYSTEM: dict(self._config.get("system_locale_map", {})),
            TTS_BACKEND_PIPER: dict(self._config.get("piper_locale_map", {})),
        }
        self._suggested: dict[str, set[str]] = {
            TTS_BACKEND_SYSTEM: set(),
            TTS_BACKEND_PIPER: set(),
        }
        self._voices: dict[str, list[dict]] = {
            TTS_BACKEND_SYSTEM: find_system_voices(),
            TTS_BACKEND_PIPER: find_piper_voices(
                str(self._config.get("piper_voices_dir", "") or "")
            ),
        }
        for backend in (TTS_BACKEND_SYSTEM, TTS_BACKEND_PIPER):
            if not self._maps[backend]:
                self._seed_mappings(backend)

        self._preview_worker: TTSPreviewWorker | None = None
        self._preview_path = ""

        self._preview_player = QMediaPlayer(self)
        self._preview_audio = QAudioOutput(self)
        self._preview_player.setAudioOutput(self._preview_audio)
        self._preview_player.playbackStateChanged.connect(self._on_player_state_changed)
        self._preview_player.errorOccurred.connect(self._on_player_error)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        backend_form = QFormLayout()
        backend_form.setSpacing(8)
        self.combo_backend = QComboBox()
        self.combo_backend.addItem("System voices", TTS_BACKEND_SYSTEM)
        self.combo_backend.addItem("Piper (local)", TTS_BACKEND_PIPER)
        backend_form.addRow("TTS Backend:", self.combo_backend)
        layout.addLayout(backend_form)

        # --- System voices ---
        self.system_group = QGroupBox("System Voices")
        system_layout = QVBoxLayout(self.system_group)
        self.lbl_system_status = QLabel("")
        self.lbl_system_status.setWordWrap(True)
        self.lbl_system_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        self.btn_refresh_system_voices = QPushButton("Refresh System Voices")
        system_layout.addWidget(self.lbl_system_status)
        system_layout.addWidget(self.btn_refresh_system_voices)
        layout.addWidget(self.system_group)

        # --- Piper ---
        self.piper_group = QGroupBox("Piper")
        piper_layout = QVBoxLayout(self.piper_group)
        piper_layout.setSpacing(8)

        piper_form = QFormLayout()
        piper_form.setSpacing(8)

        self.edit_piper_binary = QLineEdit()
        self.edit_piper_binary.setPlaceholderText("Path to piper-tts")
        self.btn_browse_piper = QPushButton("Browse...")
        binary_row = QWidget()
        binary_layout = QHBoxLayout(binary_row)
        binary_layout.setContentsMargins(0, 0, 0, 0)
        binary_layout.addWidget(self.edit_piper_binary, 1)
        binary_layout.addWidget(self.btn_browse_piper)
        self.lbl_binary_status = QLabel("")
        self.lbl_binary_status.setWordWrap(True)
        self.lbl_binary_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        piper_form.addRow("Binary:", binary_row)
        piper_form.addRow("", self.lbl_binary_status)

        self.edit_voices_dir = QLineEdit()
        self.edit_voices_dir.setPlaceholderText("Piper voices folder")
        self.btn_browse_voices_dir = QPushButton("Browse...")
        self.btn_refresh_voices = QPushButton("Refresh")
        voices_row = QWidget()
        voices_layout = QHBoxLayout(voices_row)
        voices_layout.setContentsMargins(0, 0, 0, 0)
        voices_layout.addWidget(self.edit_voices_dir, 1)
        voices_layout.addWidget(self.btn_browse_voices_dir)
        voices_layout.addWidget(self.btn_refresh_voices)
        piper_form.addRow("Voices Folder:", voices_row)

        self.spin_speed = QDoubleSpinBox()
        self.spin_speed.setRange(0.25, 4.0)
        self.spin_speed.setDecimals(2)
        self.spin_speed.setSingleStep(0.05)
        self.spin_speed.setSuffix("x")
        piper_form.addRow("Speed:", self.spin_speed)

        self.spin_speaker = QSpinBox()
        self.spin_speaker.setRange(0, 0)
        piper_form.addRow("Speaker ID:", self.spin_speaker)

        self.spin_noise_scale = QDoubleSpinBox()
        self.spin_noise_scale.setRange(0.0, 1.0)
        self.spin_noise_scale.setDecimals(3)
        self.spin_noise_scale.setSingleStep(0.01)
        piper_form.addRow("Noise Scale:", self.spin_noise_scale)

        self.spin_noise_w = QDoubleSpinBox()
        self.spin_noise_w.setRange(0.0, 1.0)
        self.spin_noise_w.setDecimals(3)
        self.spin_noise_w.setSingleStep(0.01)
        piper_form.addRow("Noise W Scale:", self.spin_noise_w)

        self.spin_sentence_silence = QDoubleSpinBox()
        self.spin_sentence_silence.setRange(0.0, 10.0)
        self.spin_sentence_silence.setDecimals(2)
        self.spin_sentence_silence.setSingleStep(0.1)
        self.spin_sentence_silence.setSuffix(" s")
        piper_form.addRow("Sentence Silence:", self.spin_sentence_silence)

        piper_layout.addLayout(piper_form)
        layout.addWidget(self.piper_group)

        # --- Locale mappings ---
        mapping_group = QGroupBox("Locale → Voice Mappings")
        mapping_layout = QVBoxLayout(mapping_group)
        mapping_layout.setSpacing(8)

        self.map_table = QTableWidget(0, 3)
        self.map_table.setHorizontalHeaderLabels(["Locale", "Voice", "Status"])
        for col in (0, 1, 2):
            self.map_table.horizontalHeader().setSectionResizeMode(
                col, QHeaderView.ResizeMode.ResizeToContents
            )
        self.map_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.map_table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.map_table.setMinimumHeight(130)
        apply_table_theme(self.map_table)
        mapping_layout.addWidget(self.map_table)

        mapping_form = QFormLayout()
        mapping_form.setSpacing(8)
        self.combo_map_locale = QComboBox()
        self.combo_map_locale.setEditable(True)
        self.combo_map_locale.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        if self.combo_map_locale.lineEdit() is not None:
            self.combo_map_locale.lineEdit().setPlaceholderText(
                "e.g. en-US, de-DE, tr-TR"
            )
        for code, label in locale_presets():
            self.combo_map_locale.addItem(label, code)
        self.combo_map_voice = QComboBox()
        self.combo_map_voice.setSizeAdjustPolicy(
            QComboBox.SizeAdjustPolicy.AdjustToContents
        )
        mapping_form.addRow("Locale:", self.combo_map_locale)
        mapping_form.addRow("Voice:", self.combo_map_voice)
        mapping_layout.addLayout(mapping_form)

        mapping_buttons = QHBoxLayout()
        self.btn_add_mapping = QPushButton("Add / Update")
        self.btn_remove_mapping = QPushButton("Remove Selected")
        self.btn_autofill_mappings = QPushButton("Auto-fill Mappings")
        mapping_buttons.addWidget(self.btn_add_mapping)
        mapping_buttons.addWidget(self.btn_remove_mapping)
        mapping_buttons.addWidget(self.btn_autofill_mappings)
        mapping_buttons.addStretch()
        mapping_layout.addLayout(mapping_buttons)

        self.lbl_mapping_status = QLabel("")
        self.lbl_mapping_status.setWordWrap(True)
        self.lbl_mapping_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        mapping_layout.addWidget(self.lbl_mapping_status)
        layout.addWidget(mapping_group)

        # --- Test ---
        test_group = QGroupBox("Test")
        test_layout = QVBoxLayout(test_group)
        test_layout.setSpacing(8)

        self.edit_test_text = QPlainTextEdit()
        self.edit_test_text.setPlaceholderText("Type text to preview...")
        self.edit_test_text.setPlainText(
            "Hello! This is a text-to-speech preview from Subtitle Editor."
        )
        self.edit_test_text.setFixedHeight(80)
        test_layout.addWidget(self.edit_test_text)

        test_buttons = QHBoxLayout()
        self.btn_play_preview = QPushButton("Play Preview")
        self.btn_stop_preview = QPushButton("Stop")
        self.btn_save_preview = QPushButton("Save Preview WAV...")
        self.btn_save_preview.setEnabled(False)
        test_buttons.addWidget(self.btn_play_preview)
        test_buttons.addWidget(self.btn_stop_preview)
        test_buttons.addWidget(self.btn_save_preview)
        test_buttons.addStretch()
        test_layout.addLayout(test_buttons)

        self.lbl_test_status = QLabel("Ready.")
        self.lbl_test_status.setWordWrap(True)
        self.lbl_test_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        test_layout.addWidget(self.lbl_test_status)
        layout.addWidget(test_group)

        self.buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.buttons.accepted.connect(self.accept)
        self.buttons.rejected.connect(self.reject)
        layout.addWidget(self.buttons)

        self._load_config(self._config)

        self.combo_backend.currentIndexChanged.connect(self._on_backend_changed)
        self.edit_piper_binary.editingFinished.connect(self._update_binary_status)
        self.edit_voices_dir.editingFinished.connect(self._on_voices_dir_changed)
        self.btn_browse_piper.clicked.connect(self._browse_piper_binary)
        self.btn_browse_voices_dir.clicked.connect(self._browse_voices_dir)
        self.btn_refresh_voices.clicked.connect(self._refresh_voices)
        self.btn_refresh_system_voices.clicked.connect(self._refresh_voices)
        self.btn_add_mapping.clicked.connect(self._add_mapping)
        self.btn_remove_mapping.clicked.connect(self._remove_mapping)
        self.btn_autofill_mappings.clicked.connect(self._autofill_mappings)
        self.combo_map_voice.currentIndexChanged.connect(self._update_voice_info)
        self.map_table.itemSelectionChanged.connect(self._on_map_selection)
        self.btn_play_preview.clicked.connect(self._play_preview)
        self.btn_stop_preview.clicked.connect(self._stop_preview)
        self.btn_save_preview.clicked.connect(self._save_preview)

        self._update_binary_status()
        self._on_backend_changed()

    @staticmethod
    def _combo_locale_value(combo: QComboBox) -> str:
        index = combo.currentIndex()
        text = combo.currentText().strip()
        if index >= 0 and text == combo.itemText(index).strip():
            data = combo.itemData(index)
            if data:
                return normalize_locale_key(str(data))
        return normalize_locale_key(text)

    def _active_backend(self) -> str:
        return str(self.combo_backend.currentData())

    def _voice_names(self, backend: str) -> set[str]:
        return {voice["name"] for voice in self._voices.get(backend, [])}

    def _voice_label(self, backend: str, name: str) -> str:
        for voice in self._voices.get(backend, []):
            if voice["name"] == name:
                return str(voice.get("label", name))
        return f"{name} (missing)"

    def _load_config(self, config: dict):
        backend_index = self.combo_backend.findData(
            config.get("backend", TTS_BACKEND_SYSTEM)
        )
        if backend_index >= 0:
            self.combo_backend.setCurrentIndex(backend_index)

        self.edit_piper_binary.setText(str(config.get("piper_binary", "") or ""))
        self.edit_voices_dir.setText(str(config.get("piper_voices_dir", "") or ""))
        self.spin_speed.setValue(float(config.get("piper_speed", PIPER_SPEED_DEFAULT)))
        self.spin_noise_scale.setValue(
            float(config.get("piper_noise_scale", PIPER_NOISE_SCALE_DEFAULT))
        )
        self.spin_noise_w.setValue(
            float(config.get("piper_noise_w", PIPER_NOISE_W_DEFAULT))
        )
        self.spin_sentence_silence.setValue(
            float(config.get("piper_sentence_silence", PIPER_SENTENCE_SILENCE_DEFAULT))
        )
        self.spin_speaker.setValue(int(config.get("piper_speaker", 0) or 0))

    def _on_backend_changed(self, *_args):
        backend = self._active_backend()
        self.piper_group.setVisible(backend == TTS_BACKEND_PIPER)
        self.system_group.setVisible(backend == TTS_BACKEND_SYSTEM)
        self._refresh_voices()

    def _resolved_piper_binary(self) -> str:
        binary = self.edit_piper_binary.text().strip()
        if not binary:
            return ""
        if os.path.isfile(binary) and os.access(binary, os.X_OK):
            return binary
        return shutil.which(binary) or ""

    def _update_binary_status(self):
        binary = self.edit_piper_binary.text().strip()
        resolved = self._resolved_piper_binary()
        if not binary:
            text = "Not found. Install piper-tts or browse to its executable."
        elif not resolved:
            text = "File not found or not executable."
        else:
            text = f"Found: {resolved}"
        self.lbl_binary_status.setText(text)

    def _browse_piper_binary(self):
        start_dir = os.path.dirname(self.edit_piper_binary.text().strip()) or os.path.expanduser("~")
        path, _ = QFileDialog.getOpenFileName(
            self, "Select piper-tts Binary", start_dir, "All Files (*)"
        )
        if path:
            self.edit_piper_binary.setText(path)
            self._update_binary_status()

    def _browse_voices_dir(self):
        start_dir = self.edit_voices_dir.text().strip() or default_piper_voices_dir()
        path = QFileDialog.getExistingDirectory(
            self, "Select Piper Voices Folder", start_dir
        )
        if path:
            self.edit_voices_dir.setText(path)
            self._refresh_voices()

    def _on_voices_dir_changed(self):
        self._refresh_voices()

    def _refresh_voices(self, *_args):
        backend = self._active_backend()
        if backend == TTS_BACKEND_PIPER:
            self._voices[TTS_BACKEND_PIPER] = find_piper_voices(
                self.edit_voices_dir.text().strip()
            )
        else:
            self._voices[TTS_BACKEND_SYSTEM] = find_system_voices()

        if backend == TTS_BACKEND_SYSTEM:
            count = len(self._voices[TTS_BACKEND_SYSTEM])
            if system_tts_available():
                self.lbl_system_status.setText(
                    f"{count} system voice(s) found."
                    if count else "No system voices found."
                )
            else:
                self.lbl_system_status.setText(
                    "System TTS is unavailable on this machine. "
                    "Install espeak-ng or select Piper."
                )

        self._populate_mapping_voice_combo()
        self._populate_map_table()
        self._update_voice_info()

    def _seed_mappings(self, backend: str):
        suggestions = suggest_locale_mappings(self._voices.get(backend, []))
        for key, voice in suggestions.items():
            if key not in self._maps[backend]:
                self._maps[backend][key] = voice
                self._suggested[backend].add(key)

    def _autofill_mappings(self):
        backend = self._active_backend()
        before = len(self._maps[backend])
        self._seed_mappings(backend)
        added = len(self._maps[backend]) - before
        self._populate_map_table()
        self.lbl_mapping_status.setText(
            f"Added {added} suggested mapping(s); review before saving."
        )

    def _populate_mapping_voice_combo(self):
        backend = self._active_backend()
        current = str(self.combo_map_voice.currentData() or "")
        voices = self._voices.get(backend, [])
        self.combo_map_voice.blockSignals(True)
        self.combo_map_voice.clear()
        for voice in voices:
            self.combo_map_voice.addItem(voice["label"], voice["name"])
        index = self.combo_map_voice.findData(current)
        self.combo_map_voice.setCurrentIndex(index if index >= 0 else 0)
        self.combo_map_voice.setEnabled(bool(voices))
        self.combo_map_voice.blockSignals(False)

    def _populate_map_table(self):
        backend = self._active_backend()
        mapping = self._maps[backend]
        names = self._voice_names(backend)

        self.map_table.blockSignals(True)
        self.map_table.setRowCount(0)
        self.map_table.setRowCount(len(mapping))
        for row, key in enumerate(sorted(mapping.keys())):
            voice = mapping[key]
            display_key = key.replace("_", "-")
            if voice not in names:
                status = "Missing voice"
            elif key in self._suggested[backend]:
                status = "Suggested"
            else:
                status = "OK"
            values = [display_key, self._voice_label(backend, voice), status]
            for col, value in enumerate(values):
                item = QTableWidgetItem(value)
                if col == 0:
                    item.setData(Qt.ItemDataRole.UserRole, key)
                self.map_table.setItem(row, col, item)
        self.map_table.blockSignals(False)

    def _selected_mapping_key(self) -> str:
        row = self.map_table.currentRow()
        if row < 0:
            return ""
        item = self.map_table.item(row, 0)
        return str(item.data(Qt.ItemDataRole.UserRole) or "") if item else ""

    def _on_map_selection(self):
        key = self._selected_mapping_key()
        if not key:
            return
        backend = self._active_backend()
        self.combo_map_locale.setEditText(key.replace("_", "-"))
        voice = self._maps[backend].get(key, "")
        index = self.combo_map_voice.findData(voice)
        if index >= 0:
            self.combo_map_voice.setCurrentIndex(index)
        self._update_voice_info()

    def _add_mapping(self):
        backend = self._active_backend()
        key = self._combo_locale_value(self.combo_map_locale)
        voice = str(self.combo_map_voice.currentData() or "").strip()
        if not key:
            self.lbl_mapping_status.setText("Enter a locale code.")
            return
        if not is_proper_locale(key):
            self.lbl_mapping_status.setText(
                "Enter a region- or script-specific locale such as de-DE or zh-Hant."
            )
            return
        if not voice:
            self.lbl_mapping_status.setText("Select a voice.")
            return
        if voice not in self._voice_names(backend):
            self.lbl_mapping_status.setText(
                "The selected voice is not installed for this backend."
            )
            return
        self._maps[backend][key] = voice
        self._suggested[backend].discard(key)
        self._populate_map_table()
        self.lbl_mapping_status.setText(f"Mapped {key} → {voice}.")

    def _remove_mapping(self):
        key = self._selected_mapping_key()
        if not key:
            self.lbl_mapping_status.setText("Select a mapping to remove.")
            return
        backend = self._active_backend()
        self._maps[backend].pop(key, None)
        self._suggested[backend].discard(key)
        self._populate_map_table()
        self.lbl_mapping_status.setText(f"Removed mapping for {key}.")

    def _update_voice_info(self, *_args):
        backend = self._active_backend()
        voice_name = str(self.combo_map_voice.currentData() or "")
        if backend == TTS_BACKEND_PIPER:
            if not voice_name:
                self.spin_speaker.setRange(0, 0)
                self.spin_speaker.setValue(0)
                self.spin_speaker.setEnabled(False)
                return
            model_path = os.path.join(
                self.edit_voices_dir.text().strip(), voice_name + ".onnx"
            )
            if not os.path.isfile(model_path):
                self.spin_speaker.setRange(0, 0)
                self.spin_speaker.setValue(0)
                self.spin_speaker.setEnabled(False)
                return
            info = piper_model_info(model_path)
            max_speaker = max(0, int(info["num_speakers"]) - 1)
            self.spin_speaker.setRange(0, max_speaker)
            self.spin_speaker.setEnabled(max_speaker > 0)
            if self.spin_speaker.value() > max_speaker:
                self.spin_speaker.setValue(max_speaker)
        else:
            self.spin_speaker.setRange(0, 0)
            self.spin_speaker.setValue(0)
            self.spin_speaker.setEnabled(False)

    def _current_config(self) -> dict:
        return {
            "backend": self._active_backend(),
            "piper_binary": self.edit_piper_binary.text().strip(),
            "piper_voices_dir": self.edit_voices_dir.text().strip(),
            "piper_speed": self.spin_speed.value(),
            "piper_speaker": self.spin_speaker.value(),
            "piper_noise_scale": self.spin_noise_scale.value(),
            "piper_noise_w": self.spin_noise_w.value(),
            "piper_sentence_silence": self.spin_sentence_silence.value(),
            "system_locale_map": dict(self._maps[TTS_BACKEND_SYSTEM]),
            "piper_locale_map": dict(self._maps[TTS_BACKEND_PIPER]),
            "preview_voice": str(self.combo_map_voice.currentData() or ""),
            "preview_locale": self._combo_locale_value(self.combo_map_locale),
        }

    def _play_preview(self):
        text = self.edit_test_text.toPlainText().strip()
        if not text:
            self.lbl_test_status.setText("Enter some text to preview.")
            return
        if self._preview_worker is not None and self._preview_worker.isRunning():
            self.lbl_test_status.setText("A preview is already being generated.")
            return

        backend = self._active_backend()
        voice = str(self.combo_map_voice.currentData() or "")
        if not voice:
            QMessageBox.warning(
                self, "No Voice Selected", "Select a voice before previewing."
            )
            return

        if backend == TTS_BACKEND_PIPER:
            if not self._resolved_piper_binary():
                QMessageBox.warning(
                    self, "Piper Binary Missing",
                    "Select a valid piper-tts binary before previewing."
                )
                return
            model_path = os.path.join(
                self.edit_voices_dir.text().strip(), voice + ".onnx"
            )
            if not os.path.isfile(model_path):
                QMessageBox.warning(
                    self, "Piper Voice Missing",
                    "Select an installed Piper voice before previewing."
                )
                return
        else:
            if not system_tts_available():
                QMessageBox.warning(
                    self, "System TTS Unavailable",
                    "No system TTS engine is available. Select Piper or install espeak-ng."
                )
                return

        self._preview_player.stop()
        self._discard_preview_file()
        self.btn_save_preview.setEnabled(False)
        self.btn_play_preview.setEnabled(False)
        self.lbl_test_status.setText("Synthesizing preview...")

        config = self._current_config()
        worker = TTSPreviewWorker(text, config, parent=self)
        self._preview_worker = worker
        worker.preview_ready.connect(self._on_preview_ready)
        worker.preview_failed.connect(self._on_preview_failed)
        worker.finished.connect(lambda: self._on_preview_worker_finished(worker))
        worker.start()

    def _on_preview_ready(self, path: str):
        self._preview_path = path
        self._preview_player.setSource(QUrl.fromLocalFile(path))
        self._preview_player.play()
        self.lbl_test_status.setText("Playing preview...")
        self.btn_save_preview.setEnabled(True)
        self.btn_play_preview.setEnabled(True)

    def _on_preview_failed(self, message: str):
        self.lbl_test_status.setText(message)
        self.btn_play_preview.setEnabled(True)

    def _on_preview_worker_finished(self, worker: TTSPreviewWorker):
        if self._preview_worker is worker:
            self._preview_worker = None
        self.btn_play_preview.setEnabled(True)

    def _on_player_state_changed(self, state):
        if (
            state == QMediaPlayer.PlaybackState.StoppedState
            and self.lbl_test_status.text() == "Playing preview..."
        ):
            self.lbl_test_status.setText("Preview finished.")

    def _on_player_error(self, _error, message: str):
        if message:
            self.lbl_test_status.setText(f"Playback error: {message}")

    def _stop_preview(self):
        self._preview_player.stop()
        worker = self._preview_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
        self.lbl_test_status.setText("Preview stopped.")

    def _discard_preview_file(self):
        path = self._preview_path
        self._preview_path = ""
        if path:
            try:
                os.remove(path)
            except OSError:
                pass

    def _save_preview(self):
        if not self._preview_path or not os.path.isfile(self._preview_path):
            self.lbl_test_status.setText("Generate a preview before saving.")
            return
        target, _ = QFileDialog.getSaveFileName(
            self, "Save TTS Preview", "tts_preview.wav", "WAV Files (*.wav)"
        )
        if not target:
            return
        try:
            shutil.copyfile(self._preview_path, target)
            self.lbl_test_status.setText(f"Saved preview to {target}")
        except OSError as exc:
            QMessageBox.warning(self, "Save Failed", f"Could not save the preview:\n{exc}")

    def accept(self):
        config = self._current_config()
        backend = config["backend"]
        names = self._voice_names(backend)

        if backend == TTS_BACKEND_PIPER:
            if not self._resolved_piper_binary():
                QMessageBox.warning(
                    self, "Piper Binary Missing",
                    "Select a valid, executable piper-tts binary."
                )
                return
            voices_dir = config["piper_voices_dir"]
            if not voices_dir or not os.path.isdir(voices_dir):
                QMessageBox.warning(
                    self, "Voices Folder Missing",
                    "Select the folder containing your Piper voice models."
                )
                return
        elif not system_tts_available():
            QMessageBox.warning(
                self, "System TTS Unavailable",
                "No system TTS engine is available. Select Piper or install espeak-ng."
            )
            return

        missing = sorted(
            key for key, voice in config[f"{backend}_locale_map"].items()
            if voice not in names
        )
        if missing:
            QMessageBox.warning(
                self,
                "Missing Voices",
                "These mappings reference voices that are not installed:\n"
                + ", ".join(missing)
                + "\n\nRemove or update them before saving."
            )
            return

        save_tts_settings(config)
        super().accept()

    def done(self, result):
        self._preview_player.stop()
        worker = self._preview_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
            worker.wait(30000)
        self._preview_worker = None
        self._discard_preview_file()
        super().done(result)


# --- Subtitle Translation ---

TRANSLATE_ENGINE_OPENAI = "openai_compatible"
TRANSLATE_DEFAULT_BASE_URL = "https://api.openai.com/v1"
TRANSLATE_DEFAULT_BATCH_SIZE = 20


def translate_settings_snapshot() -> dict:
    settings = _app_settings()

    env_key = os.environ.get("OPENAI_API_KEY", "").strip()
    env_base = os.environ.get("OPENAI_BASE_URL", "").strip()
    env_model = os.environ.get("OPENAI_MODEL", "").strip()

    try:
        saved_key = str(settings.value("translate/openai_api_key", "") or "").strip()
        saved_base = str(settings.value("translate/openai_base_url", "") or "").strip()
        saved_model = str(settings.value("translate/openai_model", "") or "").strip()
    except Exception:
        saved_key = saved_base = saved_model = ""

    def read_float(key: str, default: float, minimum: float, maximum: float) -> float:
        try:
            value = float(settings.value(key, default))
        except (TypeError, ValueError):
            value = default
        return min(maximum, max(minimum, value))

    def read_int(key: str, default: int, minimum: int, maximum: int) -> int:
        try:
            value = int(settings.value(key, default))
        except (TypeError, ValueError):
            value = default
        return min(maximum, max(minimum, value))

    remember_value = settings.value("translate/openai_remember_key", None)
    if remember_value is None:
        remember = bool(saved_key)
    elif isinstance(remember_value, bool):
        remember = remember_value
    else:
        remember = str(remember_value).strip().lower() in ("1", "true", "yes", "on")

    send_all_value = settings.value("translate/openai_send_all", False)
    if isinstance(send_all_value, bool):
        send_all = send_all_value
    else:
        send_all = str(send_all_value).strip().lower() in ("1", "true", "yes", "on")

    return {
        "engine": TRANSLATE_ENGINE_OPENAI,
        "base_url": env_base or saved_base or TRANSLATE_DEFAULT_BASE_URL,
        "model": env_model or saved_model,
        "api_key": env_key or saved_key,
        "saved_api_key": saved_key,
        "api_key_from_env": bool(env_key),
        "remember_key": remember,
        "temperature": read_float("translate/openai_temperature", 0.0, 0.0, 2.0),
        "batch_size": read_int(
            "translate/openai_batch_size", TRANSLATE_DEFAULT_BATCH_SIZE, 1, 100
        ),
        "send_all": send_all,
    }


def save_translate_settings(config: dict):
    settings = _app_settings()
    settings.setValue("translate/engine", TRANSLATE_ENGINE_OPENAI)
    settings.setValue("translate/openai_base_url", config.get("base_url", ""))
    settings.setValue("translate/openai_model", config.get("model", ""))
    settings.setValue("translate/openai_temperature", config.get("temperature", 0.0))
    settings.setValue("translate/openai_batch_size", config.get("batch_size", TRANSLATE_DEFAULT_BATCH_SIZE))
    settings.setValue("translate/openai_send_all", bool(config.get("send_all")))
    settings.setValue("translate/openai_remember_key", bool(config.get("remember_key")))

    if config.get("remember_key") and config.get("entered_api_key"):
        settings.setValue("translate/openai_api_key", config["entered_api_key"])
    elif not config.get("remember_key"):
        settings.remove("translate/openai_api_key")

    settings.sync()


def locale_display_name(code: str) -> str:
    normalized = (code or "").strip()
    parsed = parse_locale_tag(normalized)
    if parsed is not None:
        display = parsed.get_display_name("en")
        if display:
            return display
    return normalized or "the source locale"


class TranslationError(Exception):
    def __init__(self, message: str, retryable: bool = False):
        super().__init__(message)
        self.retryable = retryable


class OpenAITranslationEngine:
    """Adapter for OpenAI-compatible /chat/completions endpoints."""

    @staticmethod
    def models_url(base_url: str) -> str:
        base = (base_url or "").strip().rstrip("/")
        if base.endswith("/chat/completions"):
            base = base[:-len("/chat/completions")]
        if base.endswith("/models"):
            return base
        return base + "/models"

    @staticmethod
    def validate_config(config: dict) -> str:
        base_url = str(config.get("base_url") or "").strip()
        model = str(config.get("model") or "").strip()
        api_key = str(config.get("api_key") or "").strip()

        if not base_url:
            return "Enter the API base URL."
        if not base_url.lower().startswith(("http://", "https://")):
            return "The base URL must start with http:// or https://."
        if not model:
            return "Enter the model name."
        if "api.openai.com" in base_url.lower() and not api_key:
            return "An API key is required for the OpenAI endpoint."
        return ""

    @staticmethod
    def _strip_code_fence(text: str) -> str:
        text = text.strip()
        if text.startswith("```"):
            text = re.sub(r"^```[a-zA-Z0-9_-]*\s*", "", text)
            if text.endswith("```"):
                text = text[:-3].rstrip()
        return text

    @staticmethod
    def _extract_api_error(body: str) -> str:
        try:
            data = json.loads(body)
        except ValueError:
            return ""
        if not isinstance(data, dict):
            return ""
        error = data.get("error")
        if isinstance(error, dict):
            return str(error.get("message") or error.get("code") or "").strip()
        if isinstance(error, str):
            return error.strip()
        return str(data.get("message") or "").strip()

    @classmethod
    def _parse_content(cls, content, requested_ids: set[int]) -> dict[int, str]:
        if isinstance(content, list):
            content = "".join(
                str(part.get("text", "")) if isinstance(part, dict) else str(part)
                for part in content
            )
        if not isinstance(content, str) or not content.strip():
            raise TranslationError("The translation API returned an empty response.")

        text = cls._strip_code_fence(content)
        starts = [pos for pos in (text.find("{"), text.find("[")) if pos >= 0]
        if not starts:
            raise TranslationError(
                "The translation API did not return valid JSON.\n\n"
                f"Response:\n{text[:500]}"
            )

        try:
            payload, _end = json.JSONDecoder().raw_decode(text[min(starts):])
        except ValueError as exc:
            raise TranslationError(
                "Could not parse the translation response as JSON.\n\n"
                f"Response:\n{text[:500]}"
            ) from exc

        if isinstance(payload, dict):
            translations = payload.get("translations")
            if translations is None and all(str(key).isdigit() for key in payload.keys()):
                translations = [
                    {"id": int(key), "text": value}
                    for key, value in payload.items()
                ]
        elif isinstance(payload, list):
            translations = payload
        else:
            translations = None

        if not isinstance(translations, list):
            if isinstance(translations, dict):
                translations = [
                    {"id": key, "text": value}
                    for key, value in translations.items()
                ]
            else:
                raise TranslationError(
                    "The translation API response did not contain a translations list."
                )

        result: dict[int, str] = {}
        for item in translations:
            if not isinstance(item, dict):
                continue
            try:
                item_id = int(item.get("id"))
            except (TypeError, ValueError):
                continue
            value = item.get("text", item.get("translation", ""))
            if value is None:
                value = ""
            result[item_id] = str(value).strip()

        if set(result.keys()) != requested_ids:
            missing = sorted(requested_ids - set(result.keys()))
            extra = sorted(set(result.keys()) - requested_ids)
            details = []
            if missing:
                details.append(f"missing ids: {missing[:10]}")
            if extra:
                details.append(f"unexpected ids: {extra[:10]}")
            raise TranslationError(
                "The translation API returned the wrong number of lines"
                + (f" ({'; '.join(details)})" if details else "")
                + "."
            )
        return result

    @classmethod
    def translate_batch(
        cls,
        items: list[tuple[int, str]],
        source_locale: str,
        target_locale: str,
        config: dict
    ) -> dict[int, str]:
        base_url = str(config.get("base_url") or "").strip().rstrip("/")
        model = str(config.get("model") or "").strip()
        api_key = str(config.get("api_key") or "").strip()

        source_name = (
            "the source locale (auto-detect it)"
            if not source_locale or source_locale == "auto"
            else locale_display_name(source_locale)
        )
        target_code = str(target_locale or "").replace("_", "-")
        target_name = locale_display_name(target_locale)
        target_label = (
            f"{target_name} ({target_code})"
            if target_code and target_name != target_code
            else target_code or target_name
        )
        target_has_variant = "_" in str(target_locale) or "-" in str(target_locale)

        system_prompt = (
            "You are a professional subtitle translator. "
            f"Translate every input line from {source_name} into {target_label}. "
            "Keep translations natural, concise, and suitable for subtitles. "
            "Preserve meaning, names, numbers, and punctuation. "
            + (
                "Use the spelling, vocabulary, grammar, and punctuation "
                "appropriate for that specific locale variant. "
                if target_has_variant else ""
            )
            + "Return exactly one translation for every input id. "
            "Do not merge, split, reorder, omit, or add lines. "
            "Do not include explanations or notes. "
            "Return only valid JSON in this exact shape: "
            '{"translations":[{"id":0,"text":"..."}]}'
        )
        user_content = json.dumps(
            {"lines": [{"id": item_id, "text": text} for item_id, text in items]},
            ensure_ascii=False
        )

        payload = {
            "model": model,
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_content},
            ],
            "temperature": float(config.get("temperature", 0.0)),
            "stream": False,
        }

        headers = {
            "Content-Type": "application/json",
            "Accept": "application/json",
        }
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"

        request = urllib.request.Request(
            (
                base_url
                if base_url.endswith("/chat/completions")
                else base_url + "/chat/completions"
            ),
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST"
        )

        try:
            with urllib.request.urlopen(request, timeout=90) as response:
                body = response.read().decode("utf-8-sig", errors="replace")
        except urllib.error.HTTPError as exc:
            try:
                error_body = exc.read().decode("utf-8-sig", errors="replace")
            except Exception:
                error_body = ""
            message = cls._extract_api_error(error_body) or str(exc.reason)
            hints = {
                401: "Check the API key.",
                403: "The API key may not have access to this model.",
                404: "Check the base URL and model name.",
                429: "Rate limit exceeded. Try a smaller batch or wait.",
            }
            hint = hints.get(exc.code, "")
            raise TranslationError(
                f"Translation API error (HTTP {exc.code}): {message}"
                + (f"\n\n{hint}" if hint else ""),
                retryable=exc.code == 429 or exc.code >= 500
            ) from exc
        except urllib.error.URLError as exc:
            raise TranslationError(
                f"Could not reach the translation endpoint:\n{exc.reason}",
                retryable=True
            ) from exc
        except (TimeoutError, OSError) as exc:
            raise TranslationError(
                f"The translation request failed:\n{exc}",
                retryable=True
            ) from exc

        try:
            data = json.loads(body)
        except ValueError as exc:
            raise TranslationError(
                "The translation API returned invalid JSON.\n\n"
                f"Response:\n{body[:500]}"
            ) from exc

        try:
            content = data["choices"][0]["message"]["content"]
        except (KeyError, IndexError, TypeError) as exc:
            message = cls._extract_api_error(body)
            raise TranslationError(
                "The translation API response did not contain a message."
                + (f"\n\n{message}" if message else "")
            ) from exc

        requested_ids = {item_id for item_id, _text in items}
        return cls._parse_content(content, requested_ids)


class FetchModelsWorker(QThread):
    models_ready = pyqtSignal(list)
    fetch_failed = pyqtSignal(str)

    def __init__(self, base_url: str, api_key: str = "", parent=None):
        super().__init__(parent)
        self.base_url = base_url
        self.api_key = api_key
        self._cancelled = False
        self._response = None

    def cancel(self):
        self._cancelled = True
        response = self._response
        if response is not None:
            try:
                response.close()
            except Exception:
                pass

    def run(self):
        base_url = (self.base_url or "").strip()
        if not base_url:
            self.fetch_failed.emit("Enter the API base URL first.")
            return

        headers = {"Accept": "application/json"}
        if self.api_key.strip():
            headers["Authorization"] = f"Bearer {self.api_key.strip()}"

        url = OpenAITranslationEngine.models_url(base_url)
        request = urllib.request.Request(url, headers=headers, method="GET")

        try:
            response = urllib.request.urlopen(request, timeout=20)
            self._response = response
            with response:
                body = response.read().decode("utf-8-sig", errors="replace")
            self._response = None
        except urllib.error.HTTPError as exc:
            self._response = None
            if self._cancelled:
                return
            try:
                error_body = exc.read().decode("utf-8-sig", errors="replace")
            except Exception:
                error_body = ""
            message = (
                OpenAITranslationEngine._extract_api_error(error_body)
                or str(exc.reason)
            )
            self.fetch_failed.emit(
                f"Could not fetch models (HTTP {exc.code}): {message}"
            )
            return
        except urllib.error.URLError as exc:
            self._response = None
            if self._cancelled:
                return
            self.fetch_failed.emit(f"Could not reach the models endpoint:\n{exc.reason}")
            return
        except (TimeoutError, OSError, ValueError) as exc:
            self._response = None
            if self._cancelled:
                return
            self.fetch_failed.emit(f"Could not fetch models:\n{exc}")
            return

        if self._cancelled:
            return

        try:
            data = json.loads(body)
        except ValueError:
            self.fetch_failed.emit(
                "The models endpoint returned invalid JSON.\n\n"
                f"Response:\n{body[:400]}"
            )
            return

        if isinstance(data, dict):
            items = data.get("data")
            if items is None:
                items = data.get("models")
            if items is None:
                items = []
        elif isinstance(data, list):
            items = data
        else:
            items = []

        models: set[str] = set()
        for item in items:
            if isinstance(item, str):
                model_id = item
            elif isinstance(item, dict):
                model_id = (
                    item.get("id")
                    or item.get("name")
                    or item.get("model")
                    or ""
                )
            else:
                continue
            model_id = str(model_id).strip()
            if model_id:
                models.add(model_id)

        if not models:
            self.fetch_failed.emit("The endpoint returned no models.")
            return

        self.models_ready.emit(sorted(models, key=str.lower))


class TranslationWorker(QThread):
    progress = pyqtSignal(int, int, str)      # done, total, status
    finished_ok = pyqtSignal(dict, list)     # row -> translation, failures [(row, error)]
    failed = pyqtSignal(str)
    cancelled = pyqtSignal()

    def __init__(
        self,
        items: list[tuple[int, str]],
        source_locale: str,
        target_locale: str,
        config: dict,
        parent=None
    ):
        super().__init__(parent)
        self.items = items
        self.source_locale = source_locale
        self.target_locale = target_locale
        self.config = dict(config)
        self._cancelled = False

    def cancel(self):
        self._cancelled = True

    def _sleep(self, seconds: float) -> bool:
        end = time.monotonic() + max(0.0, seconds)
        while time.monotonic() < end:
            if self._cancelled:
                return False
            time.sleep(0.1)
        return True

    def _translate_single(
        self,
        item: tuple[int, str],
        results: dict[int, str],
        failures: list[tuple[int, str]]
    ):
        for attempt in range(3):
            if self._cancelled:
                return
            try:
                results.update(
                    OpenAITranslationEngine.translate_batch(
                        [item], self.source_locale, self.target_locale, self.config
                    )
                )
                return
            except TranslationError as exc:
                if not exc.retryable or attempt == 2:
                    failures.append((item[0], str(exc)))
                    return
                if not self._sleep(0.6 * (2 ** attempt)):
                    return

    def _translate_batch(
        self,
        batch: list[tuple[int, str]],
        results: dict[int, str],
        failures: list[tuple[int, str]]
    ):
        for attempt in range(3):
            if self._cancelled:
                return
            try:
                results.update(
                    OpenAITranslationEngine.translate_batch(
                        batch, self.source_locale, self.target_locale, self.config
                    )
                )
                return
            except TranslationError as exc:
                if not exc.retryable or attempt == 2:
                    break
                if not self._sleep(0.6 * (2 ** attempt)):
                    return

        # A failed batch is retried line by line so one bad line cannot block the rest.
        for item in batch:
            if self._cancelled:
                return
            self._translate_single(item, results, failures)

    def run(self):
        error = OpenAITranslationEngine.validate_config(self.config)
        if error:
            self.failed.emit(error)
            return

        total = len(self.items)
        if total == 0:
            self.finished_ok.emit({}, [])
            return

        if self.config.get("send_all"):
            batch_size = max(1, total)
        else:
            batch_size = max(1, min(100, int(self.config.get("batch_size", 20) or 20)))
        results: dict[int, str] = {}
        failures: list[tuple[int, str]] = []
        processed = 0

        self.progress.emit(0, total, "Starting translation...")

        for start in range(0, total, batch_size):
            if self._cancelled:
                self.cancelled.emit()
                return
            batch = self.items[start:start + batch_size]
            self._translate_batch(batch, results, failures)
            processed += len(batch)
            self.progress.emit(
                processed, total,
                f"Translated {processed}/{total} line(s)..."
            )

        if self._cancelled:
            self.cancelled.emit()
            return
        self.finished_ok.emit(results, failures)


class TranslateSubtitlesDialog(QDialog):
    def __init__(
        self,
        subtitles: list[dict],
        selected_indices: list[int],
        source_locale: str = "",
        translation_locale: str = "",
        parent=None
    ):
        super().__init__(parent)
        self.setWindowTitle("Translate Subtitles")
        self.resize(720, 720)

        self._subtitles = subtitles
        self._selected_indices = sorted({
            idx for idx in selected_indices if 0 <= idx < len(subtitles)
        })
        self._config = translate_settings_snapshot()
        self._test_worker: TranslationWorker | None = None
        self._fetch_worker: FetchModelsWorker | None = None
        self._request_items: list[tuple[int, str]] = []
        self._request_source = ""
        self._request_target = ""
        self._request_config: dict = {}

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        engine_group = QGroupBox("Translation Engine")
        engine_layout = QVBoxLayout(engine_group)
        engine_form = QFormLayout()
        engine_form.setSpacing(8)

        self.combo_engine = QComboBox()
        self.combo_engine.addItem("OpenAI-compatible", TRANSLATE_ENGINE_OPENAI)
        engine_form.addRow("Engine:", self.combo_engine)

        self.edit_base_url = QLineEdit()
        self.edit_base_url.setPlaceholderText("https://api.openai.com/v1")
        engine_form.addRow("Base URL:", self.edit_base_url)

        self.combo_model = QComboBox()
        self.combo_model.setEditable(True)
        self.combo_model.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        if self.combo_model.lineEdit() is not None:
            self.combo_model.lineEdit().setPlaceholderText(
                "e.g. gpt-4o-mini or a local model name"
            )
        self.btn_fetch_models = QPushButton("Fetch Models")
        self.btn_fetch_models.setToolTip(
            "Query the endpoint's /models route and list available models."
        )
        model_row = QWidget()
        model_layout = QHBoxLayout(model_row)
        model_layout.setContentsMargins(0, 0, 0, 0)
        model_layout.addWidget(self.combo_model, 1)
        model_layout.addWidget(self.btn_fetch_models)
        engine_form.addRow("Model:", model_row)

        self.edit_api_key = QLineEdit()
        self.edit_api_key.setEchoMode(QLineEdit.EchoMode.Password)
        engine_form.addRow("API Key:", self.edit_api_key)

        self.chk_remember_key = QCheckBox("Remember API key in app settings")
        self.chk_remember_key.setToolTip(
            "When unchecked, the key is used only for this session."
        )
        engine_form.addRow("", self.chk_remember_key)

        self.spin_temperature = QDoubleSpinBox()
        self.spin_temperature.setRange(0.0, 2.0)
        self.spin_temperature.setDecimals(2)
        self.spin_temperature.setSingleStep(0.1)
        self.spin_temperature.setValue(0.0)
        engine_form.addRow("Temperature:", self.spin_temperature)

        self.spin_batch_size = QSpinBox()
        self.spin_batch_size.setRange(1, 100)
        self.spin_batch_size.setValue(TRANSLATE_DEFAULT_BATCH_SIZE)
        self.spin_batch_size.setToolTip(
            "Large batches may exceed the model's output-token limit."
        )
        engine_form.addRow("Lines per Request:", self.spin_batch_size)

        self.chk_send_all = QCheckBox("Send all lines in one request (ignore batch size)")
        self.chk_send_all.setToolTip(
            "Sends every targeted line in a single request. "
            "May exceed the model's output-token limit for large files."
        )
        engine_form.addRow("", self.chk_send_all)

        engine_layout.addLayout(engine_form)

        self.lbl_engine_status = QLabel("")
        self.lbl_engine_status.setWordWrap(True)
        self.lbl_engine_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        engine_layout.addWidget(self.lbl_engine_status)
        layout.addWidget(engine_group)

        locale_group = QGroupBox("Locales")
        locale_layout = QVBoxLayout(locale_group)
        locale_form = QFormLayout()
        locale_form.setSpacing(8)

        self.combo_source = self._build_locale_combo(include_auto=True, current=source_locale)
        self.combo_target = self._build_locale_combo(
            include_auto=False, current=translation_locale
        )
        locale_form.addRow("Source Locale:", self.combo_source)
        locale_form.addRow("Target Locale:", self.combo_target)

        self.chk_selected = QCheckBox(
            f"Translate only selected rows ({len(self._selected_indices)})"
        )
        self.chk_selected.setEnabled(bool(self._selected_indices))
        self.chk_selected.setChecked(
            0 < len(self._selected_indices) < len(subtitles)
        )
        locale_form.addRow("", self.chk_selected)
        locale_layout.addLayout(locale_form)
        layout.addWidget(locale_group)

        test_group = QGroupBox("Test")
        test_layout = QVBoxLayout(test_group)
        self.btn_test = QPushButton("Test Translation")
        test_layout.addWidget(self.btn_test)

        self.test_preview = QPlainTextEdit()
        self.test_preview.setReadOnly(True)
        self.test_preview.setPlaceholderText("Test result appears here.")
        self.test_preview.setFixedHeight(75)
        test_layout.addWidget(self.test_preview)

        self.lbl_test_status = QLabel("")
        self.lbl_test_status.setWordWrap(True)
        self.lbl_test_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        test_layout.addWidget(self.lbl_test_status)
        layout.addWidget(test_group)

        self.buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.buttons.button(QDialogButtonBox.StandardButton.Ok).setText("Translate")
        self.buttons.accepted.connect(self.accept)
        self.buttons.rejected.connect(self.reject)
        layout.addWidget(self.buttons)

        self.edit_base_url.setText(str(self._config.get("base_url", "")))
        self.combo_model.setEditText(str(self._config.get("model", "")))
        saved_key = str(self._config.get("saved_api_key", "") or "")
        if self._config.get("api_key_from_env"):
            self.edit_api_key.setText("")
            self.edit_api_key.setPlaceholderText("Using OPENAI_API_KEY from environment")
        else:
            self.edit_api_key.setText(saved_key)
        self.chk_remember_key.setChecked(bool(self._config.get("remember_key")))
        self.spin_temperature.setValue(float(self._config.get("temperature", 0.0)))
        self.spin_batch_size.setValue(int(self._config.get("batch_size", 20)))
        send_all = bool(self._config.get("send_all"))
        self.chk_send_all.setChecked(send_all)
        self.spin_batch_size.setEnabled(not send_all)

        self.edit_base_url.textChanged.connect(self._update_engine_status)
        self.combo_model.editTextChanged.connect(self._update_engine_status)
        self.edit_api_key.textChanged.connect(self._update_engine_status)
        self.btn_fetch_models.clicked.connect(self._fetch_models)
        self.chk_send_all.toggled.connect(self._on_send_all_toggled)
        self.btn_test.clicked.connect(self._test_translation)

        self._update_engine_status()

    def _build_locale_combo(self, include_auto: bool, current: str) -> QComboBox:
        combo = QComboBox()
        combo.setEditable(True)
        combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        if combo.lineEdit() is not None:
            combo.lineEdit().setPlaceholderText("Select a locale")

        if include_auto:
            combo.addItem("Auto-detect", "auto")
        for code, label in locale_presets():
            combo.addItem(label, code)

        target = (current or "").strip()
        if not target:
            if include_auto:
                combo.setCurrentIndex(0)
            else:
                combo.setCurrentText("")
            return combo

        index = combo.findData(target.lower())
        if index >= 0:
            combo.setCurrentIndex(index)
        else:
            combo.setCurrentText(target)
        return combo

    @staticmethod
    def _combo_locale_code(combo: QComboBox) -> str:
        text = combo.currentText().strip()
        if text.lower() in ("auto-detect", "auto"):
            return "auto"
        index = combo.currentIndex()
        raw = text
        if index >= 0 and text == combo.itemText(index).strip():
            raw = str(combo.itemData(index) or "").strip()
        if not raw:
            return ""
        normalized = normalize_locale_tag(raw)
        return normalized or raw.lower().replace("_", "-")

    def _current_config(self) -> dict:
        entered_key = self.edit_api_key.text().strip()
        env_key = os.environ.get("OPENAI_API_KEY", "").strip()
        return {
            "engine": TRANSLATE_ENGINE_OPENAI,
            "base_url": self.edit_base_url.text().strip(),
            "model": self.combo_model.currentText().strip(),
            "api_key": entered_key or env_key,
            "entered_api_key": entered_key,
            "api_key_from_env": bool(not entered_key and env_key),
            "remember_key": self.chk_remember_key.isChecked(),
            "temperature": self.spin_temperature.value(),
            "batch_size": self.spin_batch_size.value(),
            "send_all": self.chk_send_all.isChecked(),
        }

    def _update_engine_status(self, *_args):
        config = self._current_config()
        error = OpenAITranslationEngine.validate_config(config)
        if error:
            text = error
        else:
            if config["api_key_from_env"]:
                key_note = "API key loaded from OPENAI_API_KEY."
            elif config["api_key"]:
                key_note = "API key configured."
            else:
                key_note = "No API key set; local endpoints may not need one."
            text = f"Ready. {key_note}"
        self.lbl_engine_status.setText(text)

    def _on_send_all_toggled(self, checked: bool):
        self.spin_batch_size.setEnabled(not checked)

    def _fetch_models(self):
        if self._fetch_worker is not None and self._fetch_worker.isRunning():
            return

        base_url = self.edit_base_url.text().strip()
        if not base_url:
            self.lbl_engine_status.setText("Enter the API base URL first.")
            return

        config = self._current_config()
        self.btn_fetch_models.setEnabled(False)
        self.lbl_engine_status.setText("Fetching models...")

        worker = FetchModelsWorker(base_url, config.get("api_key", ""), parent=self)
        self._fetch_worker = worker

        def on_ready(models: list):
            current = self.combo_model.currentText().strip()
            self.combo_model.blockSignals(True)
            self.combo_model.clear()
            self.combo_model.addItems(models)
            if current:
                self.combo_model.setEditText(current)
            elif models:
                self.combo_model.setCurrentIndex(0)
            self.combo_model.blockSignals(False)

            self._update_engine_status()
            self.lbl_engine_status.setText(
                f"Fetched {len(models)} model(s). {self.lbl_engine_status.text()}"
            )

        def on_failed(message: str):
            self.lbl_engine_status.setText(message)

        def on_finished():
            if self._fetch_worker is worker:
                self._fetch_worker = None
            self.btn_fetch_models.setEnabled(True)

        worker.models_ready.connect(on_ready)
        worker.fetch_failed.connect(on_failed)
        worker.finished.connect(on_finished)
        worker.start()

    def _target_indices(self) -> list[int]:
        use_selected = self.chk_selected.isChecked() and bool(self._selected_indices)
        return self._selected_indices if use_selected else list(range(len(self._subtitles)))

    def _collect_pairs(self, indices: list[int] | None = None) -> list[tuple[int, str]]:
        if indices is None:
            indices = self._target_indices()
        pairs: list[tuple[int, str]] = []
        for idx in indices:
            text = str(self._subtitles[idx].get("text", "")).strip()
            if text:
                pairs.append((idx, text))
        return pairs

    def _validate(self, require_lines: bool = True) -> str:
        config = self._current_config()
        error = OpenAITranslationEngine.validate_config(config)
        if error:
            return error

        source = self._combo_locale_code(self.combo_source)
        target = self._combo_locale_code(self.combo_target)
        if not target:
            return "Choose a target locale."
        if not is_proper_locale(target):
            return "Choose a region- or script-specific target locale (for example pt-BR)."
        if source != "auto" and not is_proper_locale(source):
            return "Choose a region- or script-specific source locale, or use Auto-detect."
        if source != "auto" and source == target:
            return "Source and target locales must be different."
        if require_lines and not self._collect_pairs():
            return "There are no non-empty subtitle lines to translate."
        return ""

    def _test_translation(self):
        if self._test_worker is not None and self._test_worker.isRunning():
            self.lbl_test_status.setText("A test translation is already running.")
            return

        error = self._validate()
        if error:
            QMessageBox.warning(self, "Translation Setup", error)
            return

        pairs = self._collect_pairs()
        if not pairs:
            self.lbl_test_status.setText("No non-empty subtitle lines to test.")
            return

        idx, text = pairs[0]
        config = self._current_config()
        source = self._combo_locale_code(self.combo_source)
        target = self._combo_locale_code(self.combo_target)

        self.btn_test.setEnabled(False)
        self.lbl_test_status.setText("Testing translation...")
        self.test_preview.setPlainText("")

        worker = TranslationWorker([(idx, text)], source, target, config, parent=self)
        self._test_worker = worker

        def on_finished(results: dict, failures: list):
            if results:
                translated = next(iter(results.values()))
                self.test_preview.setPlainText(f"{text}\n→\n{translated}")
                self.lbl_test_status.setText("Test translation successful.")
            elif failures:
                self.lbl_test_status.setText(failures[0][1])
            else:
                self.lbl_test_status.setText("The engine returned no translation.")

        def on_failed(message: str):
            self.lbl_test_status.setText(message)

        def on_worker_finished():
            if self._test_worker is worker:
                self._test_worker = None
            self.btn_test.setEnabled(True)

        worker.finished_ok.connect(on_finished)
        worker.failed.connect(on_failed)
        worker.finished.connect(on_worker_finished)
        worker.start()

    def accept(self):
        error = self._validate()
        if error:
            QMessageBox.warning(self, "Translation Setup", error)
            return

        indices = self._target_indices()
        pairs = self._collect_pairs(indices)
        existing = [
            idx for idx, _text in pairs
            if str(self._subtitles[idx].get("translation", "")).strip()
        ]

        if existing:
            box = QMessageBox(self)
            box.setWindowTitle("Existing Translations")
            box.setIcon(QMessageBox.Icon.Question)
            box.setText(
                f"{len(existing)} of {len(pairs)} targeted line(s) already have translations."
            )
            box.setInformativeText("Replace them all, or only fill lines without a translation?")
            replace_btn = box.addButton("Replace All", QMessageBox.ButtonRole.AcceptRole)
            fill_btn = box.addButton("Fill Empty Only", QMessageBox.ButtonRole.ActionRole)
            cancel_btn = box.addButton(QMessageBox.StandardButton.Cancel)
            box.setDefaultButton(fill_btn)
            box.exec()
            clicked = box.clickedButton()
            if clicked is None or clicked is cancel_btn:
                return
            if clicked is fill_btn:
                pairs = [
                    (idx, text) for idx, text in pairs
                    if not str(self._subtitles[idx].get("translation", "")).strip()
                ]
                if not pairs:
                    QMessageBox.information(
                        self,
                        "Nothing to Translate",
                        "Every targeted line already has a translation."
                    )
                    return

        if not pairs:
            QMessageBox.information(
                self, "Nothing to Translate", "There are no non-empty lines to translate."
            )
            return

        config = self._current_config()
        source = self._combo_locale_code(self.combo_source)
        target = self._combo_locale_code(self.combo_target)
        save_translate_settings(config)

        self._request_items = pairs
        self._request_source = source
        self._request_target = target
        self._request_config = config
        super().accept()

    def get_request(self) -> tuple[list[tuple[int, str]], str, str, dict]:
        return (
            self._request_items,
            self._request_source,
            self._request_target,
            self._request_config,
        )

    def done(self, result):
        worker = self._test_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
            worker.wait(30000)
        self._test_worker = None

        fetch_worker = self._fetch_worker
        if fetch_worker is not None and fetch_worker.isRunning():
            fetch_worker.cancel()
            fetch_worker.wait(5000)
        self._fetch_worker = None
        super().done(result)


# --- Locale Metadata Dialog ---

class LocaleMetadataDialog(QDialog):
    def __init__(self, source_locale: str = "", translation_locale: str = "", parent=None):
        super().__init__(parent)
        self.setWindowTitle("Locale Metadata")
        self.resize(380, 160)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        form = QFormLayout()
        form.setSpacing(8)

        self.combo_source = self._build_locale_combo(source_locale)
        self.combo_translation = self._build_locale_combo(translation_locale)

        form.addRow("Original Content Locale:", self.combo_source)
        form.addRow("Translation Locale:", self.combo_translation)

        hint = QLabel(
            "Presets are region- or script-specific. You can type any proper locale "
            "such as de-DE, pt-BR, or zh-Hant. Language-only tags such as de are not accepted."
        )
        hint.setWordWrap(True)
        hint.setStyleSheet(f"color: {get_theme_colors()['muted_text']}; font-size: 12px;")

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout.addLayout(form)
        layout.addWidget(hint)
        layout.addWidget(buttons)

    def _build_locale_combo(self, current_code: str) -> QComboBox:
        combo = QComboBox()
        combo.setEditable(True)
        combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)

        combo.addItem("Not set", "")
        matched_idx = 0
        clean_current = normalize_locale_tag(current_code) or current_code.strip()
        for idx, (tag, label) in enumerate(locale_presets(), start=1):
            combo.addItem(label, tag)
            if tag.lower() == clean_current.lower():
                matched_idx = idx

        if matched_idx > 0:
            combo.setCurrentIndex(matched_idx)
        elif clean_current:
            combo.setEditText(clean_current)
        else:
            combo.setCurrentIndex(0)

        return combo

    @staticmethod
    def _extract_code(combo: QComboBox) -> str:
        text = combo.currentText().strip()
        index = combo.currentIndex()
        raw = text
        if index >= 0 and text == combo.itemText(index).strip():
            raw = str(combo.itemData(index) or "").strip()
        if not raw:
            return ""
        normalized = normalize_locale_tag(raw)
        return normalized or raw

    def get_locales(self) -> tuple[str, str]:
        return (
            self._extract_code(self.combo_source),
            self._extract_code(self.combo_translation),
        )

    def accept(self):
        source, target = self.get_locales()
        if source and not is_proper_locale(source):
            QMessageBox.warning(
                self, "Invalid Locale",
                "The original content locale must include a region or script "
                "(for example de-DE or zh-Hant)."
            )
            return
        if target and not is_proper_locale(target):
            QMessageBox.warning(
                self, "Invalid Locale",
                "The translation locale must include a region or script "
                "(for example pt-BR or de-AT)."
            )
            return
        super().accept()


# --- Merge Short Lines Dialog ---

class MergeShortLinesDialog(QDialog):
    def __init__(self, subtitles: list[dict], parent=None):
        super().__init__(parent)
        self.setWindowTitle("Merge Short Lines")
        self.resize(760, 480)
        self._source_subtitles = copy.deepcopy(subtitles)
        self.merged_result: list[dict] = copy.deepcopy(subtitles)

        layout = QVBoxLayout(self)
        layout.setSpacing(8)

        controls = QHBoxLayout()
        lbl_param = QLabel("Pause Threshold (ms):")
        self.spin_threshold = QSpinBox()
        self.spin_threshold.setRange(0, 10000)
        self.spin_threshold.setSingleStep(50)
        self.spin_threshold.setValue(300)
        self.spin_threshold.setSuffix(" ms")
        self.spin_threshold.valueChanged.connect(self._update_preview)

        self.lbl_summary = QLabel("")
        self.lbl_summary.setStyleSheet("font-weight: bold; color: #4caf50;")

        controls.addWidget(lbl_param)
        controls.addWidget(self.spin_threshold)
        controls.addSpacing(16)
        controls.addWidget(self.lbl_summary)
        controls.addStretch()

        self.preview_table = QTableWidget(0, 5)
        self.preview_table.setHorizontalHeaderLabels(
            ["Start (s)", "End (s)", "Duration (s)", "Merged", "Resulting Subtitle Text"]
        )
        for col in (0, 1, 2, 3):
            self.preview_table.horizontalHeader().setSectionResizeMode(col, QHeaderView.ResizeMode.ResizeToContents)
        self.preview_table.horizontalHeader().setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
        self.preview_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.preview_table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.preview_table.setWordWrap(True)
        apply_table_theme(self.preview_table)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.button(QDialogButtonBox.StandardButton.Ok).setText("Apply Merge")
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout.addLayout(controls)
        layout.addWidget(self.preview_table, stretch=1)
        layout.addWidget(buttons)

        self._update_preview(self.spin_threshold.value())

    def _update_preview(self, threshold_ms: int):
        colors = get_theme_colors()
        merged_pairs = merge_subtitles_by_pause(self._source_subtitles, threshold_ms)
        self.merged_result = [sub for sub, _ in merged_pairs]

        orig_count = len(self._source_subtitles)
        new_count = len(merged_pairs)
        reduced = orig_count - new_count
        self.lbl_summary.setText(f"{orig_count} lines → {new_count} lines ({reduced} merged)")

        self.preview_table.setRowCount(new_count)
        for row, (sub, count) in enumerate(merged_pairs):
            duration = max(0.0, sub["end"] - sub["start"])
            items = [
                QTableWidgetItem(f"{sub['start']:.2f}"),
                QTableWidgetItem(f"{sub['end']:.2f}"),
                QTableWidgetItem(f"{duration:.2f}"),
                QTableWidgetItem(f"{count}x" if count > 1 else "1"),
                QTableWidgetItem(sub["text"])
            ]
            items[3].setTextAlignment(Qt.AlignmentFlag.AlignCenter)

            for col, item in enumerate(items):
                if count > 1:
                    item.setBackground(colors["merged_bg"])
                    item.setForeground(colors["merged_fg"])
                self.preview_table.setItem(row, col, item)


# --- Manual Subtitle Offset Dialog ---

class OffsetSubtitlesDialog(QDialog):
    PREVIEW_LIMIT = 200

    def __init__(self, subtitles: list[dict], selected_indices: list[int], parent=None):
        super().__init__(parent)
        self.setWindowTitle("Shift Subtitle Timings")
        self.resize(840, 500)

        self._subtitles = subtitles
        self._selected_indices = sorted({
            idx for idx in selected_indices if 0 <= idx < len(subtitles)
        })

        layout = QVBoxLayout(self)
        layout.setSpacing(8)

        controls = QHBoxLayout()
        controls.addWidget(QLabel("Offset:"))

        self.spin_offset = QDoubleSpinBox()
        self.spin_offset.setRange(-86400.0, 86400.0)
        self.spin_offset.setDecimals(3)
        self.spin_offset.setSingleStep(0.1)
        self.spin_offset.setSuffix(" s")
        self.spin_offset.setValue(0.0)
        self.spin_offset.setMinimumWidth(130)
        self.spin_offset.valueChanged.connect(self._update_preview)
        controls.addWidget(self.spin_offset)

        for label, delta in (("-1 s", -1.0), ("-0.1 s", -0.1), ("+0.1 s", 0.1), ("+1 s", 1.0)):
            btn = QPushButton(label)
            btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            btn.clicked.connect(lambda _checked=False, d=delta: self._nudge(d))
            controls.addWidget(btn)

        controls.addStretch()
        layout.addLayout(controls)

        self.chk_selected = QCheckBox(
            f"Apply only to selected rows ({len(self._selected_indices)})"
        )
        self.chk_selected.setEnabled(bool(self._selected_indices))
        self.chk_selected.setChecked(
            0 < len(self._selected_indices) < len(subtitles)
        )
        self.chk_selected.toggled.connect(self._update_preview)
        layout.addWidget(self.chk_selected)

        self.lbl_summary = QLabel("")
        self.lbl_summary.setWordWrap(True)
        self.lbl_summary.setStyleSheet("font-weight: bold; color: #4caf50;")
        layout.addWidget(self.lbl_summary)

        self.preview_table = QTableWidget(0, 4)
        self.preview_table.setHorizontalHeaderLabels(
            ["Line", "Before (start → end)", "After (start → end)", "Subtitle Text"]
        )
        for col in (0, 1, 2):
            self.preview_table.horizontalHeader().setSectionResizeMode(
                col, QHeaderView.ResizeMode.ResizeToContents
            )
        self.preview_table.horizontalHeader().setSectionResizeMode(
            3, QHeaderView.ResizeMode.Stretch
        )
        self.preview_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.preview_table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.preview_table.setWordWrap(True)
        apply_table_theme(self.preview_table)
        layout.addWidget(self.preview_table, stretch=1)

        self.buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.buttons.button(QDialogButtonBox.StandardButton.Ok).setText("Apply Offset")
        self.buttons.accepted.connect(self.accept)
        self.buttons.rejected.connect(self.reject)
        layout.addWidget(self.buttons)

        self._update_preview()

    def _nudge(self, delta: float):
        self.spin_offset.setValue(self.spin_offset.value() + delta)

    def _target_indices(self) -> list[int]:
        use_selected = (
            self.chk_selected.isChecked() and bool(self._selected_indices)
        )
        return self._selected_indices if use_selected else list(range(len(self._subtitles)))

    def _update_preview(self, *_args):
        delta = self.spin_offset.value()
        indices = self._target_indices()
        ok_button = self.buttons.button(QDialogButtonBox.StandardButton.Ok)
        ok_button.setEnabled(abs(delta) > 1e-9 and bool(indices))

        self.preview_table.setUpdatesEnabled(False)
        self.preview_table.setRowCount(0)
        self.preview_table.setRowCount(min(len(indices), self.PREVIEW_LIMIT))

        clamped = 0
        colors = get_theme_colors()
        for row, idx in enumerate(indices[:self.PREVIEW_LIMIT]):
            sub = self._subtitles[idx]
            start = float(sub["start"])
            end = float(sub["end"])
            new_start = start + delta
            new_end = end + delta
            is_clamped = new_start < 0.0 or new_end < 0.0
            if is_clamped:
                clamped += 1
            new_start = max(0.0, new_start)
            new_end = max(0.0, new_end)
            if new_end <= new_start:
                new_end = new_start + 0.05

            items = [
                QTableWidgetItem(str(idx + 1)),
                QTableWidgetItem(f"{format_srt_time(start)} → {format_srt_time(end)}"),
                QTableWidgetItem(f"{format_srt_time(new_start)} → {format_srt_time(new_end)}"),
                QTableWidgetItem(sub.get("text", "")),
            ]
            items[0].setTextAlignment(Qt.AlignmentFlag.AlignCenter)
            if is_clamped:
                for item in items:
                    item.setBackground(colors["active_bg"])
                    item.setForeground(colors["active_fg"])
            for col, item in enumerate(items):
                self.preview_table.setItem(row, col, item)

        # Count clamped rows beyond the preview window too.
        for idx in indices[self.PREVIEW_LIMIT:]:
            sub = self._subtitles[idx]
            if float(sub["start"]) + delta < 0.0 or float(sub["end"]) + delta < 0.0:
                clamped += 1

        self.preview_table.setUpdatesEnabled(True)
        if self.preview_table.rowCount():
            self.preview_table.resizeRowsToContents()

        if abs(delta) <= 1e-9:
            self.lbl_summary.setText("Enter a positive or negative offset to shift subtitle timings.")
            return

        sign = "+" if delta > 0 else ""
        summary = (
            f"{len(indices)} line(s) will shift by {sign}{delta:.3f} s."
        )
        if clamped:
            summary += f" {clamped} line(s) before 00:00 will be clamped."
        if len(indices) > self.PREVIEW_LIMIT:
            summary += f" Showing first {self.PREVIEW_LIMIT} lines."
        self.lbl_summary.setText(summary)

    def get_result(self) -> list[dict]:
        delta = self.spin_offset.value()
        result = copy.deepcopy(self._subtitles)
        if abs(delta) <= 1e-9:
            return result

        indices = self._target_indices()
        for idx in indices:
            sub = result[idx]
            start = max(0.0, float(sub["start"]) + delta)
            end = max(0.0, float(sub["end"]) + delta)
            if end <= start:
                end = start + 0.05
            sub["start"] = round(start, 3)
            sub["end"] = round(end, 3)

        if len(indices) < len(result):
            result.sort(key=lambda item: item["start"])
        return result


class ExtendSubtitlesDialog(QDialog):
    PREVIEW_LIMIT = 200
    MIN_DURATION = 0.05

    def __init__(
        self,
        subtitles: list[dict],
        selected_indices: list[int],
        media_duration: float = 0.0,
        parent=None
    ):
        super().__init__(parent)
        self.setWindowTitle("Extend Subtitle Durations")
        self.resize(920, 560)

        self._subtitles = subtitles
        self._selected_indices = sorted({
            idx for idx in selected_indices if 0 <= idx < len(subtitles)
        })
        self._media_duration = max(0.0, float(media_duration or 0.0))

        # Neighbor lookups over all subtitles, independent of the selected subset.
        order = sorted(
            range(len(subtitles)),
            key=lambda i: (
                float(subtitles[i]["start"]),
                float(subtitles[i]["end"]),
                i
            )
        )
        self._prev_max_end: dict[int, float | None] = {}
        running_end: float | None = None
        for idx in order:
            self._prev_max_end[idx] = running_end
            end = float(subtitles[idx]["end"])
            running_end = end if running_end is None else max(running_end, end)

        self._next_min_start: dict[int, float | None] = {}
        running_start: float | None = None
        for idx in reversed(order):
            self._next_min_start[idx] = running_start
            start = float(subtitles[idx]["start"])
            running_start = start if running_start is None else min(running_start, start)

        layout = QVBoxLayout(self)
        layout.setSpacing(8)

        form = QFormLayout()
        form.setSpacing(8)

        self.combo_method = QComboBox()
        self.combo_method.addItem("Add fixed time", "fixed")
        self.combo_method.addItem("Reach minimum duration", "minimum")
        self.combo_method.addItem("Fill gap to next line", "fill")
        form.addRow("Method:", self.combo_method)

        self.lbl_placement = QLabel("Placement:")
        self.combo_placement = QComboBox()
        self.combo_placement.addItem("Both sides (symmetric)", "both")
        self.combo_placement.addItem("End only", "end")
        self.combo_placement.addItem("Start only", "start")
        form.addRow(self.lbl_placement, self.combo_placement)

        self.lbl_amount = QLabel("Amount:")
        self.amount_row = QWidget()
        amount_layout = QHBoxLayout(self.amount_row)
        amount_layout.setContentsMargins(0, 0, 0, 0)
        self.spin_amount = QDoubleSpinBox()
        self.spin_amount.setRange(0.001, 3600.0)
        self.spin_amount.setDecimals(3)
        self.spin_amount.setSingleStep(0.1)
        self.spin_amount.setSuffix(" s")
        self.spin_amount.setValue(0.5)
        self.spin_amount.setMinimumWidth(130)
        amount_layout.addWidget(self.spin_amount)
        for label, delta in (("+0.1 s", 0.1), ("+0.5 s", 0.5), ("+1 s", 1.0)):
            btn = QPushButton(label)
            btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            btn.clicked.connect(lambda _checked=False, d=delta: self._nudge_amount(d))
            amount_layout.addWidget(btn)
        amount_layout.addStretch()
        form.addRow(self.lbl_amount, self.amount_row)

        self.lbl_minimum = QLabel("Minimum duration:")
        self.minimum_row = QWidget()
        minimum_layout = QHBoxLayout(self.minimum_row)
        minimum_layout.setContentsMargins(0, 0, 0, 0)
        self.spin_minimum = QDoubleSpinBox()
        self.spin_minimum.setRange(self.MIN_DURATION, 3600.0)
        self.spin_minimum.setDecimals(3)
        self.spin_minimum.setSingleStep(0.1)
        self.spin_minimum.setSuffix(" s")
        self.spin_minimum.setValue(2.0)
        self.spin_minimum.setMinimumWidth(130)
        minimum_layout.addWidget(self.spin_minimum)
        minimum_layout.addStretch()
        form.addRow(self.lbl_minimum, self.minimum_row)

        layout.addLayout(form)

        limits_row = QHBoxLayout()
        self.chk_overlap = QCheckBox("Avoid overlapping adjacent subtitles")
        self.chk_overlap.setChecked(True)
        self.chk_overlap.setToolTip(
            "Cap the end at the next subtitle's start and the start at the previous line's end."
        )
        limits_row.addWidget(self.chk_overlap)

        self.chk_media = QCheckBox("Stop at media end")
        if self._media_duration > 0.0:
            self.chk_media.setChecked(True)
            self.chk_media.setToolTip(
                f"Media duration: {format_display_time(self._media_duration)}"
            )
        else:
            self.chk_media.setChecked(False)
            self.chk_media.setEnabled(False)
            self.chk_media.setToolTip("Open a video or audio file to enable this limit.")
        limits_row.addWidget(self.chk_media)
        limits_row.addStretch()
        layout.addLayout(limits_row)

        self.chk_selected = QCheckBox(
            f"Apply only to selected rows ({len(self._selected_indices)})"
        )
        self.chk_selected.setEnabled(bool(self._selected_indices))
        self.chk_selected.setChecked(
            0 < len(self._selected_indices) < len(subtitles)
        )
        layout.addWidget(self.chk_selected)

        self.lbl_summary = QLabel("")
        self.lbl_summary.setWordWrap(True)
        self.lbl_summary.setStyleSheet("font-weight: bold; color: #4caf50;")
        layout.addWidget(self.lbl_summary)

        self.preview_table = QTableWidget(0, 5)
        self.preview_table.setHorizontalHeaderLabels(
            ["Line", "Before (start → end)", "After (start → end)", "Change", "Subtitle Text"]
        )
        for col in (0, 1, 2, 3):
            self.preview_table.horizontalHeader().setSectionResizeMode(
                col, QHeaderView.ResizeMode.ResizeToContents
            )
        self.preview_table.horizontalHeader().setSectionResizeMode(
            4, QHeaderView.ResizeMode.Stretch
        )
        self.preview_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.preview_table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.preview_table.setWordWrap(True)
        apply_table_theme(self.preview_table)
        layout.addWidget(self.preview_table, stretch=1)

        self.buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        self.buttons.button(QDialogButtonBox.StandardButton.Ok).setText("Apply Extension")
        self.buttons.accepted.connect(self.accept)
        self.buttons.rejected.connect(self.reject)
        layout.addWidget(self.buttons)

        self.combo_method.currentIndexChanged.connect(self._on_method_changed)
        self.combo_placement.currentIndexChanged.connect(self._update_preview)
        self.spin_amount.valueChanged.connect(self._update_preview)
        self.spin_minimum.valueChanged.connect(self._update_preview)
        self.chk_overlap.toggled.connect(self._update_preview)
        self.chk_media.toggled.connect(self._update_preview)
        self.chk_selected.toggled.connect(self._update_preview)

        self._on_method_changed()

    def _nudge_amount(self, delta: float):
        self.spin_amount.setValue(self.spin_amount.value() + delta)

    @staticmethod
    def _set_row_visible(label: QLabel, field: QWidget, visible: bool):
        label.setVisible(visible)
        field.setVisible(visible)

    def _on_method_changed(self, *_args):
        method = str(self.combo_method.currentData())
        is_fill = method == "fill"
        self._set_row_visible(self.lbl_placement, self.combo_placement, not is_fill)
        self._set_row_visible(self.lbl_amount, self.amount_row, method == "fixed")
        self._set_row_visible(self.lbl_minimum, self.minimum_row, method == "minimum")
        self.chk_overlap.setVisible(not is_fill)
        self._update_preview()

    def _target_indices(self) -> list[int]:
        use_selected = self.chk_selected.isChecked() and bool(self._selected_indices)
        return self._selected_indices if use_selected else list(range(len(self._subtitles)))

    def _compute_changes(self) -> dict[int, tuple[float, float, bool]]:
        method = str(self.combo_method.currentData())
        placement = str(self.combo_placement.currentData())
        amount = self.spin_amount.value()
        min_duration = self.spin_minimum.value()
        cap_overlap = self.chk_overlap.isChecked()
        cap_media = self.chk_media.isChecked() and self._media_duration > 0.0

        changes: dict[int, tuple[float, float, bool]] = {}
        for idx in self._target_indices():
            sub = self._subtitles[idx]
            start = float(sub["start"])
            end = float(sub["end"])
            duration = max(0.0, end - start)
            capped = False

            if method == "fill":
                target_end = self._next_min_start.get(idx)
                if target_end is None:
                    if not cap_media:
                        continue
                    target_end = self._media_duration
                if cap_media and target_end > self._media_duration:
                    target_end = self._media_duration
                    capped = True
                if target_end <= end + 1e-9:
                    continue
                new_start, new_end = start, target_end
            else:
                if method == "minimum":
                    if duration >= min_duration - 1e-9:
                        continue
                    added = min_duration - duration
                else:
                    added = amount
                if added <= 1e-9:
                    continue

                if placement == "end":
                    new_start, new_end = start, end + added
                elif placement == "start":
                    new_start, new_end = start - added, end
                else:
                    new_start, new_end = start - added / 2.0, end + added / 2.0

                if cap_overlap:
                    prev_end = self._prev_max_end.get(idx)
                    if prev_end is not None and new_start < prev_end:
                        new_start = prev_end
                        capped = True
                    next_start = self._next_min_start.get(idx)
                    if next_start is not None and new_end > next_start:
                        new_end = next_start
                        capped = True

                if new_start < 0.0:
                    new_start = 0.0
                    capped = True

                if cap_media and new_end > self._media_duration:
                    new_end = self._media_duration
                    capped = True

                # An extension should never shorten or move a line inward.
                new_start = min(new_start, start)
                new_end = max(new_end, end)

            if new_end - new_start < self.MIN_DURATION:
                continue

            rounded_start = round(new_start, 3)
            rounded_end = round(new_end, 3)
            if (
                abs(rounded_start - start) <= 1e-9
                and abs(rounded_end - end) <= 1e-9
            ):
                continue
            changes[idx] = (rounded_start, rounded_end, capped)

        return changes

    def _update_preview(self, *_args):
        changes = self._compute_changes()
        targets = self._target_indices()

        ok_button = self.buttons.button(QDialogButtonBox.StandardButton.Ok)
        ok_button.setEnabled(bool(changes))

        shown = list(changes.items())[:self.PREVIEW_LIMIT]
        colors = get_theme_colors()
        self.preview_table.setUpdatesEnabled(False)
        self.preview_table.setRowCount(len(shown))
        total_added = 0.0
        capped_count = 0

        for row, (idx, (new_start, new_end, capped)) in enumerate(shown):
            sub = self._subtitles[idx]
            start = float(sub["start"])
            end = float(sub["end"])
            old_duration = max(0.0, end - start)
            new_duration = max(0.0, new_end - new_start)
            added = new_duration - old_duration
            total_added += added
            if capped:
                capped_count += 1

            items = [
                QTableWidgetItem(str(idx + 1)),
                QTableWidgetItem(f"{format_srt_time(start)} → {format_srt_time(end)}"),
                QTableWidgetItem(f"{format_srt_time(new_start)} → {format_srt_time(new_end)}"),
                QTableWidgetItem(f"+{added:.3f} s"),
                QTableWidgetItem(sub.get("text", "")),
            ]
            items[0].setTextAlignment(Qt.AlignmentFlag.AlignCenter)
            items[3].setTextAlignment(Qt.AlignmentFlag.AlignCenter)
            if capped:
                for item in items:
                    item.setBackground(colors["active_bg"])
                    item.setForeground(colors["active_fg"])
            for col, item in enumerate(items):
                self.preview_table.setItem(row, col, item)

        for idx, (_new_start, _new_end, capped) in list(changes.items())[self.PREVIEW_LIMIT:]:
            sub = self._subtitles[idx]
            total_added += (
                (_new_end - _new_start)
                - max(0.0, float(sub["end"]) - float(sub["start"]))
            )
            if capped:
                capped_count += 1

        self.preview_table.setUpdatesEnabled(True)
        if self.preview_table.rowCount():
            self.preview_table.resizeRowsToContents()

        if not changes:
            if targets:
                self.lbl_summary.setText("No lines will change with these settings.")
            else:
                self.lbl_summary.setText("No subtitle lines available.")
            return

        summary = (
            f"{len(changes)} of {len(targets)} line(s) will be extended "
            f"(total +{total_added:.3f} s)."
        )
        if capped_count:
            summary += f" {capped_count} line(s) capped by neighbors or the media end."
        unchanged = len(targets) - len(changes)
        if unchanged > 0:
            summary += f" {unchanged} line(s) unchanged."
        if len(changes) > self.PREVIEW_LIMIT:
            summary += f" Showing first {self.PREVIEW_LIMIT} lines."
        self.lbl_summary.setText(summary)

    def get_result(self) -> list[dict]:
        changes = self._compute_changes()
        result = copy.deepcopy(self._subtitles)
        if not changes:
            return result

        start_moved = False
        for idx, (new_start, new_end, _capped) in changes.items():
            if abs(new_start - float(self._subtitles[idx]["start"])) > 1e-9:
                start_moved = True
            result[idx]["start"] = new_start
            result[idx]["end"] = new_end

        if start_moved:
            result.sort(key=lambda item: item["start"])
        return result


# --- Editor Warning Settings Dialog ---

class EditorWarningsDialog(QDialog):
    COUNT_MODES = [
        ("Subtitle", "subtitle"),
        ("Translation", "translation"),
        ("Subtitle + Translation", "both"),
    ]

    def __init__(self, enabled: bool, limit: int, count_mode: str, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Editor Warnings")
        self.resize(420, 220)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        form = QFormLayout()
        form.setSpacing(8)

        self.chk_enabled = QCheckBox("Highlight subtitles over the character limit")
        self.chk_enabled.setChecked(enabled)

        self.spin_limit = QSpinBox()
        self.spin_limit.setRange(1, 500)
        self.spin_limit.setSuffix(" chars")
        self.spin_limit.setValue(max(1, min(500, int(limit))))

        self.combo_count = QComboBox()
        for label, value in self.COUNT_MODES:
            self.combo_count.addItem(label, value)
        index = self.combo_count.findData(count_mode)
        if index >= 0:
            self.combo_count.setCurrentIndex(index)

        form.addRow("", self.chk_enabled)
        form.addRow("Character Limit:", self.spin_limit)
        form.addRow("Count:", self.combo_count)
        layout.addLayout(form)

        hint = QLabel(
            "Character counts collapse whitespace and count visible Unicode "
            "characters. Only the relevant subtitle cell is highlighted, and "
            "warnings are shown before exporting media clips."
        )
        hint.setWordWrap(True)
        hint.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        layout.addWidget(hint)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

        self.chk_enabled.toggled.connect(self._update_state)
        self._update_state()

    def _update_state(self, *_args):
        enabled = self.chk_enabled.isChecked()
        self.spin_limit.setEnabled(enabled)
        self.combo_count.setEnabled(enabled)

    def get_settings(self) -> dict:
        return {
            "enabled": self.chk_enabled.isChecked(),
            "limit": self.spin_limit.value(),
            "count_mode": str(self.combo_count.currentData() or "subtitle"),
        }


# --- Appearance Settings Dialog ---

class AppearanceDialog(QDialog):
    OPTIONS = [
        ("Auto (system)", APPEARANCE_AUTO),
        ("Dark", APPEARANCE_DARK),
        ("Light", APPEARANCE_LIGHT),
    ]

    def __init__(self, preference: str, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Appearance")
        self.resize(380, 170)

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        form = QFormLayout()
        form.setSpacing(8)
        self.combo_theme = QComboBox()
        for label, value in self.OPTIONS:
            self.combo_theme.addItem(label, value)
        index = self.combo_theme.findData(preference)
        if index >= 0:
            self.combo_theme.setCurrentIndex(index)
        form.addRow("Theme:", self.combo_theme)
        layout.addLayout(form)

        hint = QLabel(
            "Auto follows Qt's color scheme and, on GNOME-family desktops, the "
            "system color-scheme setting. Dark/Light override the palette "
            "immediately."
        )
        hint.setWordWrap(True)
        hint.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        layout.addWidget(hint)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

    def get_preference(self) -> str:
        return str(self.combo_theme.currentData() or APPEARANCE_AUTO)


# --- Whisper.cpp Workers & Dialog ---

class WhisperModelDownloadWorker(QThread):
    progress = pyqtSignal(int, int, int)  # percent (-1 if unknown), downloaded bytes, total bytes
    download_finished = pyqtSignal(str)   # model path
    download_failed = pyqtSignal(str)
    download_cancelled = pyqtSignal()

    def __init__(self, model_name: str, target_dir: str, parent=None):
        super().__init__(parent)
        self.model_name = model_name
        self.target_dir = target_dir
        self._cancelled = False
        self._response = None

    def cancel(self):
        self._cancelled = True
        response = self._response
        if response is not None:
            try:
                response.close()
            except Exception:
                pass

    def run(self):
        os.makedirs(self.target_dir, exist_ok=True)
        dest_path = os.path.join(self.target_dir, f"ggml-{self.model_name}.bin")
        partial_path = dest_path + ".part"
        url = WHISPER_MODEL_REPO_URL.format(name=self.model_name)

        try:
            request = urllib.request.Request(url, headers={"User-Agent": "SubtitleEditor/1.0"})
            with urllib.request.urlopen(request, timeout=60) as response, open(partial_path, "wb") as handle:
                self._response = response
                try:
                    total = int(response.headers.get("Content-Length") or 0)
                except (TypeError, ValueError):
                    total = 0

                downloaded = 0
                last_emit = 0.0
                while not self._cancelled:
                    chunk = response.read(256 * 1024)
                    if not chunk:
                        break
                    handle.write(chunk)
                    downloaded += len(chunk)
                    now = time.monotonic()
                    if now - last_emit >= 0.2:
                        percent = int(downloaded * 100 / total) if total > 0 else -1
                        self.progress.emit(percent, downloaded, total)
                        last_emit = now

            self._response = None
            if self._cancelled:
                if os.path.exists(partial_path):
                    os.remove(partial_path)
                self.download_cancelled.emit()
                return

            if total > 0 and downloaded < total:
                raise IOError(f"Incomplete download ({downloaded} of {total} bytes).")

            os.replace(partial_path, dest_path)
            self.progress.emit(100, downloaded, downloaded)
            self.download_finished.emit(dest_path)
        except Exception as exc:
            self._response = None
            if os.path.exists(partial_path):
                try:
                    os.remove(partial_path)
                except OSError:
                    pass
            if self._cancelled:
                self.download_cancelled.emit()
            else:
                self.download_failed.emit(
                    f"Could not download the Whisper model.\n\n{exc}\n\nURL: {url}"
                )


class WhisperWorker(QThread):
    progress = pyqtSignal(int, str)          # percent, stage description
    finished_ok = pyqtSignal(list, str)      # subtitles, auto-detected locale
    failed = pyqtSignal(str)
    cancelled = pyqtSignal()

    def __init__(
        self,
        media_path: str,
        binary: str,
        model: str,
        locale: str = "auto",
        threads: int = 4,
        use_gpu: bool = True,
        translate: bool = False,
        max_len: int = 0,
        split_on_word: bool = False,
        vad_model: str = "",
        parent=None
    ):
        super().__init__(parent)
        self.media_path = media_path
        self.binary = binary
        self.model = model
        self.locale = (locale or "auto").strip().lower()
        self.threads = max(1, int(threads))
        self.use_gpu = use_gpu
        self.translate = translate
        self.max_len = max(0, int(max_len))
        self.split_on_word = split_on_word
        self.vad_model = vad_model
        self._cancelled = False
        self._proc: subprocess.Popen | None = None

    def cancel(self):
        self._cancelled = True
        proc = self._proc
        if proc is not None and proc.poll() is None:
            try:
                proc.terminate()
            except OSError:
                pass

    @staticmethod
    def _terminate_proc(proc: subprocess.Popen | None):
        if proc is None:
            return
        if proc.poll() is None:
            try:
                proc.terminate()
            except OSError:
                pass
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                try:
                    proc.kill()
                except OSError:
                    pass
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    pass

    @staticmethod
    def _format_stderr(stderr: bytes, max_lines: int = 15) -> str:
        text = stderr.decode("utf-8", errors="replace").strip()
        if not text:
            return ""
        lines = [line[:500] for line in text.splitlines() if line.strip()]
        return "\n".join(lines[-max_lines:])

    @staticmethod
    def _summarize_output(
        lines: list[str],
        error_lines: list[str] | None = None,
        max_lines: int = 8
    ) -> str:
        """Prefers actual error lines over whisper.cpp's usage dump."""
        priority = error_lines if error_lines is not None else [
            line for line in lines
            if re.match(r"^(error|fatal)\b", line, re.IGNORECASE)
            or "failed to" in line.lower()
        ]
        chosen = priority[-max_lines:] if priority else lines[-max_lines:]
        return "\n".join(chosen)

    def run(self):
        tmp_dir = tempfile.mkdtemp(prefix="sub_editor_whisper_")
        wav_path = os.path.join(tmp_dir, "audio.wav")
        out_prefix = os.path.join(tmp_dir, "transcript")
        try:
            if not self._extract_audio(wav_path):
                if self._cancelled:
                    self.cancelled.emit()
                return
            if self._cancelled:
                self.cancelled.emit()
                return
            self._transcribe(wav_path, out_prefix)
        finally:
            proc = self._proc
            self._proc = None
            self._terminate_proc(proc)
            shutil.rmtree(tmp_dir, ignore_errors=True)

    def _extract_audio(self, wav_path: str) -> bool:
        self.progress.emit(1, "Extracting audio track with FFmpeg...")
        cmd = [
            "ffmpeg", "-y", "-v", "error",
            "-i", self.media_path,
            "-vn", "-map", "0:a:0",
            "-ac", "1", "-ar", "16000",
            "-c:a", "pcm_s16le",
            wav_path,
        ]

        stderr = b""
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            self._proc = proc
            try:
                _stdout, stderr = proc.communicate()
            finally:
                self._proc = None
        except FileNotFoundError:
            if not self._cancelled:
                self.failed.emit(
                    "Could not find 'ffmpeg' in system PATH.\n\n"
                    "FFmpeg is required to extract audio for Whisper."
                )
            return False
        except OSError as exc:
            if not self._cancelled:
                self.failed.emit(f"FFmpeg could not be started:\n{exc}")
            return False

        if self._cancelled:
            return False
        if proc.returncode != 0:
            detail = self._format_stderr(stderr) or f"Exit code {proc.returncode}"
            if "matches no streams" in detail or "does not contain any stream" in detail:
                self.failed.emit(
                    "This media file does not contain an audio track, "
                    "so there is nothing to transcribe."
                )
                return
            self.failed.emit(f"FFmpeg failed to extract audio:\n\n{detail}")
            return False
        if not os.path.isfile(wav_path) or os.path.getsize(wav_path) == 0:
            self.failed.emit(
                "FFmpeg produced an empty audio file.\n\n"
                "Does this media file contain an audio track?"
            )
            return False
        return True

    def _transcribe(self, wav_path: str, out_prefix: str):
        self.progress.emit(5, "Loading Whisper model...")
        whisper_locale = (self.locale or "auto").strip().lower().replace("_", "-")
        if whisper_locale != "auto":
            whisper_locale = whisper_locale.split("-")[0]
        cmd = [
            self.binary,
            "-m", self.model,
            "-f", wav_path,
            "-osrt",
            "-of", out_prefix,
            "-l", whisper_locale or "auto",
            "-t", str(self.threads),
            "--print-progress",
        ]
        if not self.use_gpu:
            cmd.append("-ng")
        if self.translate:
            cmd.append("-tr")
        if self.max_len > 0:
            cmd.extend(["-ml", str(self.max_len)])
            if self.split_on_word:
                cmd.append("-sow")
        if self.vad_model:
            cmd.extend(["--vad", "-vm", self.vad_model])

        tail: list[str] = []
        error_lines: list[str] = []
        detected_locale = ""
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            self._proc = proc
        except FileNotFoundError:
            if not self._cancelled:
                self.failed.emit(f"whisper.cpp binary not found:\n{self.binary}")
            return
        except OSError as exc:
            if not self._cancelled:
                self.failed.emit(f"Could not start whisper.cpp:\n{exc}")
            return

        try:
            stderr_pipe = proc.stderr
            assert stderr_pipe is not None
            for raw in iter(stderr_pipe.readline, b""):
                if self._cancelled:
                    break
                line = raw.decode("utf-8", errors="replace").strip()
                if not line:
                    continue
                tail.append(line[:500])
                if len(tail) > 30:
                    tail.pop(0)
                if (
                    re.match(r"^(error|fatal)\b", line, re.IGNORECASE)
                    or "failed to" in line.lower()
                ):
                    error_lines.append(line[:500])
                    if len(error_lines) > 20:
                        error_lines.pop(0)

                match = re.search(r"progress\s*=\s*(\d+)\s*%", line)
                if match:
                    whisper_pct = max(0, min(100, int(match.group(1))))
                    percent = min(99, 5 + int(round(whisper_pct * 0.95)))
                    self.progress.emit(percent, f"Transcribing... {whisper_pct}%")

                match = re.search(r"auto-detected language:\s*([A-Za-z]{2,3})", line)
                if match:
                    detected_locale = match.group(1).lower()
        finally:
            if proc.stderr is not None:
                try:
                    proc.stderr.close()
                except OSError:
                    pass

        if self._cancelled:
            self._terminate_proc(proc)
            self._proc = None
            self.cancelled.emit()
            return

        returncode = proc.wait()
        self._proc = None
        if returncode != 0:
            detail = self._summarize_output(tail, error_lines) or f"Exit code {returncode}"
            self.failed.emit(
                f"whisper.cpp failed (exit code {returncode}).\n\n{detail}"
            )
            return

        srt_path = out_prefix + ".srt"
        if not os.path.isfile(srt_path):
            detail = self._summarize_output(tail, error_lines)
            self.failed.emit(
                "whisper.cpp finished but did not produce an SRT file."
                + (f"\n\n{detail}" if detail else "")
            )
            return

        try:
            with open(srt_path, "r", encoding="utf-8-sig", errors="replace") as handle:
                subtitles = normalize_generated_subtitles(parse_srt(handle.read()))
        except OSError as exc:
            self.failed.emit(f"Could not read the generated SRT file:\n{exc}")
            return

        if not subtitles:
            self.failed.emit(
                "Whisper did not detect any speech in this audio.\n\n"
                "Try a larger model, disable 'Translate to English', or check the audio track."
            )
            return

        self.progress.emit(100, "Transcription complete.")
        self.finished_ok.emit(subtitles, detected_locale)


class WhisperGenerateDialog(QDialog):
    def __init__(self, source_locale: str = "", parent=None):
        super().__init__(parent)
        self.setWindowTitle("Generate Subtitles with Whisper")
        self.resize(660, 440)

        self._settings = _app_settings()
        self._download_worker: WhisperModelDownloadWorker | None = None

        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        form = QFormLayout()
        form.setSpacing(8)

        # Binary
        self.binary_edit = QLineEdit()
        self.binary_edit.setPlaceholderText("Path to whisper-cli / whisper-cpp")
        self.binary_browse_btn = QPushButton("Browse...")
        self.binary_browse_btn.clicked.connect(self._browse_binary)
        binary_row = QWidget()
        binary_layout = QHBoxLayout(binary_row)
        binary_layout.setContentsMargins(0, 0, 0, 0)
        binary_layout.addWidget(self.binary_edit, 1)
        binary_layout.addWidget(self.binary_browse_btn)
        self.binary_status = QLabel("")
        self.binary_status.setWordWrap(True)
        self.binary_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        self.binary_edit.editingFinished.connect(self._update_binary_status)
        form.addRow("whisper.cpp Binary:", binary_row)
        form.addRow("", self.binary_status)

        # Model
        self.model_combo = QComboBox()
        self.model_combo.setSizeAdjustPolicy(QComboBox.SizeAdjustPolicy.AdjustToContents)
        self.model_browse_btn = QPushButton("Browse...")
        self.model_browse_btn.clicked.connect(self._browse_model)
        self.model_download_btn = QPushButton("Download Model...")
        self.model_download_btn.clicked.connect(self._download_model)
        model_row = QWidget()
        model_layout = QHBoxLayout(model_row)
        model_layout.setContentsMargins(0, 0, 0, 0)
        model_layout.addWidget(self.model_combo, 1)
        model_layout.addWidget(self.model_browse_btn)
        model_layout.addWidget(self.model_download_btn)
        self.model_status = QLabel("")
        self.model_status.setWordWrap(True)
        self.model_status.setStyleSheet(
            f"color: {get_theme_colors()['muted_text']}; font-size: 12px;"
        )
        form.addRow("Model:", model_row)
        form.addRow("", self.model_status)

        # Locale
        self.locale_combo = QComboBox()
        self.locale_combo.setEditable(True)
        self.locale_combo.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        self.locale_combo.addItem("Auto-detect", "auto")
        for code, label in locale_presets():
            self.locale_combo.addItem(label, code)
        form.addRow("Spoken Locale:", self.locale_combo)

        # Threads / GPU
        cpu_count = os.cpu_count() or 4
        default_threads = min(8, cpu_count)
        self.threads_spin = QSpinBox()
        self.threads_spin.setRange(1, max(2, cpu_count * 2))
        self.threads_spin.setValue(default_threads)
        form.addRow("Threads:", self.threads_spin)

        self.gpu_check = QCheckBox("Use GPU acceleration (if the build supports it)")
        self.gpu_check.setChecked(True)
        form.addRow("", self.gpu_check)

        self.translate_check = QCheckBox("Translate to English")
        form.addRow("", self.translate_check)

        # Line splitting
        self.max_len_spin = QSpinBox()
        self.max_len_spin.setRange(0, 200)
        self.max_len_spin.setSpecialValueText("Model default")
        self.max_len_spin.setSuffix(" chars")
        self.max_len_spin.valueChanged.connect(
            lambda value: self.split_word_check.setEnabled(value > 0)
        )
        form.addRow("Max Segment Length:", self.max_len_spin)

        self.split_word_check = QCheckBox("Split long segments on word boundaries")
        self.split_word_check.setEnabled(False)
        form.addRow("", self.split_word_check)

        # VAD
        self.vad_check = QCheckBox("Enable Voice Activity Detection (requires a VAD model)")
        self.vad_check.toggled.connect(self._on_vad_toggled)
        form.addRow("", self.vad_check)

        self.vad_edit = QLineEdit()
        self.vad_edit.setPlaceholderText("Path to ggml-silero VAD model (optional)")
        self.vad_edit.setEnabled(False)
        self.vad_browse_btn = QPushButton("Browse...")
        self.vad_browse_btn.setEnabled(False)
        self.vad_browse_btn.clicked.connect(self._browse_vad_model)
        vad_row = QWidget()
        vad_layout = QHBoxLayout(vad_row)
        vad_layout.setContentsMargins(0, 0, 0, 0)
        vad_layout.addWidget(self.vad_edit, 1)
        vad_layout.addWidget(self.vad_browse_btn)
        form.addRow("VAD Model:", vad_row)

        layout.addLayout(form)

        hint = QLabel(
            "Tip: 'Large v3 Turbo' offers the best speed/accuracy balance for most videos."
        )
        hint.setWordWrap(True)
        hint.setStyleSheet(f"color: {get_theme_colors()['muted_text']}; font-size: 12px;")
        layout.addWidget(hint)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

        self._load_settings(source_locale)

    # --- Settings ---

    def _setting_int(self, key: str, default: int) -> int:
        try:
            return int(self._settings.value(key, default))
        except (TypeError, ValueError):
            return default

    def _setting_bool(self, key: str, default: bool) -> bool:
        value = self._settings.value(key, default)
        if isinstance(value, bool):
            return value
        if isinstance(value, str):
            return value.strip().lower() in ("1", "true", "yes", "on")
        return bool(value)

    def _load_settings(self, source_locale: str):
        saved_binary = str(self._settings.value("whisper/binary", "") or "").strip()
        self.binary_edit.setText(saved_binary or find_whisper_binary())

        saved_model = str(self._settings.value("whisper/model", "") or "").strip()
        self._refresh_models(saved_model)

        saved_locale = str(self._settings.value("whisper/locale", "") or "").strip()
        target_locale = saved_locale or source_locale.strip() or "auto"
        idx = self.locale_combo.findData(target_locale)
        if idx >= 0:
            self.locale_combo.setCurrentIndex(idx)
        else:
            self.locale_combo.setCurrentText(target_locale)

        self.threads_spin.setValue(
            self._setting_int("whisper/threads", self.threads_spin.value())
        )
        self.gpu_check.setChecked(self._setting_bool("whisper/use_gpu", True))
        self.translate_check.setChecked(self._setting_bool("whisper/translate", False))
        self.max_len_spin.setValue(self._setting_int("whisper/max_len", 0))
        self.split_word_check.setChecked(
            self._setting_bool("whisper/split_on_word", False)
        )
        self.split_word_check.setEnabled(self.max_len_spin.value() > 0)

        self.vad_edit.setText(str(self._settings.value("whisper/vad_model", "") or ""))
        self.vad_check.setChecked(self._setting_bool("whisper/vad_enabled", False))
        self._on_vad_toggled(self.vad_check.isChecked())

        self._update_binary_status()
        self._update_model_status()

    def _save_settings(self, config: dict):
        settings = self._settings
        settings.setValue("whisper/binary", config["binary"])
        settings.setValue("whisper/model", config["model"])
        settings.setValue("whisper/locale", config["locale"])
        settings.setValue("whisper/threads", config["threads"])
        settings.setValue("whisper/use_gpu", config["use_gpu"])
        settings.setValue("whisper/translate", config["translate"])
        settings.setValue("whisper/max_len", config["max_len"])
        settings.setValue("whisper/split_on_word", config["split_on_word"])
        settings.setValue("whisper/vad_model", self.vad_edit.text().strip())
        settings.setValue("whisper/vad_enabled", self.vad_check.isChecked())
        settings.sync()

    # --- Widget helpers ---

    def _browse_binary(self):
        start_dir = os.path.dirname(self.binary_edit.text().strip()) or os.path.expanduser("~")
        path, _ = QFileDialog.getOpenFileName(
            self, "Select whisper.cpp Binary", start_dir, "All Files (*)"
        )
        if path:
            self.binary_edit.setText(path)
            self._update_binary_status()

    def _browse_model(self):
        current = self.current_model_path()
        start_dir = os.path.dirname(current) if current else _whisper_models_dir()
        path, _ = QFileDialog.getOpenFileName(
            self,
            "Select Whisper Model",
            start_dir,
            "Whisper Models (ggml-*.bin *.bin);;All Files (*)"
        )
        if path:
            self._refresh_models(path)

    def _browse_vad_model(self):
        start_dir = os.path.dirname(self.vad_edit.text().strip()) or _whisper_models_dir()
        path, _ = QFileDialog.getOpenFileName(
            self,
            "Select VAD Model",
            start_dir,
            "Whisper Models (ggml-*.bin *.bin);;All Files (*)"
        )
        if path:
            self.vad_edit.setText(path)

    def _on_vad_toggled(self, checked: bool):
        self.vad_edit.setEnabled(checked)
        self.vad_browse_btn.setEnabled(checked)

    def _update_binary_status(self):
        binary = self.binary_edit.text().strip()
        muted = get_theme_colors()["muted_text"]
        if not binary:
            self.binary_status.setText(
                "Not found. Install whisper.cpp (e.g. 'sudo apt install whisper.cpp') or browse to the binary."
            )
        elif not os.path.isfile(binary) or not os.access(binary, os.X_OK):
            self.binary_status.setText("Binary not found or not executable.")
        else:
            version = whisper_binary_version(binary)
            self.binary_status.setText(f"Found: {version}" if version else "Binary found.")
        self.binary_status.setStyleSheet(f"color: {muted}; font-size: 12px;")

    def _refresh_models(self, select_path: str = ""):
        self.model_combo.blockSignals(True)
        self.model_combo.clear()
        models = find_whisper_models()
        if select_path:
            select_path = os.path.abspath(os.path.expanduser(select_path))
            if select_path not in models and os.path.isfile(select_path):
                models.insert(0, select_path)

        if models:
            for path in models:
                self.model_combo.addItem(whisper_model_display_name(path), path)
            index = self.model_combo.findData(select_path) if select_path else -1
            if index < 0:
                saved = str(self._settings.value("whisper/model", "") or "").strip()
                index = self.model_combo.findData(saved)
            self.model_combo.setCurrentIndex(index if index >= 0 else 0)
        else:
            self.model_combo.addItem("No models found — click Download Model...", "")

        self.model_combo.blockSignals(False)
        self._update_model_status()

    def _update_model_status(self):
        path = self.current_model_path()
        muted = get_theme_colors()["muted_text"]
        if path and os.path.isfile(path):
            size_mb = os.path.getsize(path) / (1024 * 1024)
            self.model_status.setText(f"{path}  ({size_mb:.0f} MB)")
        else:
            self.model_status.setText("No model selected. Download one or browse to a ggml model file.")
        self.model_status.setStyleSheet(f"color: {muted}; font-size: 12px;")

    def current_model_path(self) -> str:
        data = self.model_combo.currentData()
        return str(data).strip() if data else ""

    def _current_locale(self) -> str:
        text = self.locale_combo.currentText().strip()
        if not text or text.lower() in ("auto-detect", "auto"):
            return "auto"
        index = self.locale_combo.currentIndex()
        raw = text
        if index >= 0 and text == self.locale_combo.itemText(index).strip():
            raw = str(self.locale_combo.itemData(index) or "").strip()
        if not raw:
            return "auto"
        normalized = normalize_locale_tag(raw)
        return normalized or raw.lower().replace("_", "-")

    # --- Model downloader ---

    @staticmethod
    def _human_size(num_bytes: int) -> str:
        if num_bytes >= 1_000_000_000:
            return f"{num_bytes / 1_000_000_000:.1f} GB"
        return f"{num_bytes / 1_000_000:.0f} MB"

    def _download_model(self):
        if self._download_worker is not None and self._download_worker.isRunning():
            QMessageBox.information(
                self, "Download in Progress", "A model download is already running."
            )
            return

        labels = [
            f"{label}  —  ggml-{slug}.bin"
            for slug, label, _size in WHISPER_MODEL_CHOICES
        ]
        default_index = next(
            (i for i, (slug, _l, _s) in enumerate(WHISPER_MODEL_CHOICES)
             if slug == "large-v3-turbo"),
            0
        )
        choice, ok = QInputDialog.getItem(
            self,
            "Download Whisper Model",
            "Select a model to download:",
            labels,
            default_index,
            False
        )
        if not ok or not choice:
            return

        model_index = labels.index(choice)
        slug, label, approx_size = WHISPER_MODEL_CHOICES[model_index]
        target_dir = _whisper_models_dir()
        dest_path = os.path.join(target_dir, f"ggml-{slug}.bin")

        if os.path.isfile(dest_path) and os.path.getsize(dest_path) > 1_000_000:
            self._refresh_models(dest_path)
            QMessageBox.information(
                self,
                "Model Already Downloaded",
                f"{label} is already available at:\n{dest_path}"
            )
            return

        confirm = QMessageBox.question(
            self,
            "Download Whisper Model",
            f"Download {label}?\n\n"
            f"Approximate download size: {self._human_size(approx_size)}\n"
            f"Destination: {dest_path}\n\n"
            "The download runs in the background and can be cancelled.",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.Yes
        )
        if confirm != QMessageBox.StandardButton.Yes:
            return

        try:
            os.makedirs(target_dir, exist_ok=True)
        except OSError as exc:
            QMessageBox.warning(
                self, "Download Failed", f"Could not create the model folder:\n{exc}"
            )
            return

        file_name = os.path.basename(dest_path)
        progress = QProgressDialog(
            f"Downloading {file_name}...", "Cancel", 0, 100, self
        )
        progress.setWindowTitle("Download Whisper Model")
        progress.setWindowModality(Qt.WindowModality.WindowModal)
        progress.setMinimumDuration(0)
        progress.setAutoClose(False)
        progress.setAutoReset(False)
        progress.setValue(0)

        worker = WhisperModelDownloadWorker(slug, target_dir, parent=self)
        self._download_worker = worker

        def close_progress():
            progress.close()
            self._download_worker = None

        def on_progress(percent: int, downloaded: int, total: int):
            if percent >= 0:
                progress.setValue(percent)
            downloaded_txt = self._human_size(downloaded)
            if total > 0:
                progress.setLabelText(
                    f"Downloading {file_name} — {downloaded_txt} of {self._human_size(total)}"
                )
            else:
                progress.setLabelText(f"Downloading {file_name} — {downloaded_txt}")

        def on_finished(path: str):
            close_progress()
            self._refresh_models(path)
            QMessageBox.information(
                self, "Download Complete", f"Model downloaded to:\n{path}"
            )

        def on_failed(message: str):
            close_progress()
            QMessageBox.warning(self, "Download Failed", message)

        def on_cancelled():
            close_progress()
            QMessageBox.information(
                self, "Download Cancelled", "The model download was cancelled."
            )

        progress.canceled.connect(worker.cancel)
        worker.progress.connect(on_progress)
        worker.download_finished.connect(on_finished)
        worker.download_failed.connect(on_failed)
        worker.download_cancelled.connect(on_cancelled)
        worker.start()

    # --- Validation / result ---

    def reject(self):
        worker = self._download_worker
        if worker is not None and worker.isRunning():
            worker.cancel()
            worker.wait(5000)
            self._download_worker = None
        super().reject()

    def accept(self):
        binary = self.binary_edit.text().strip()
        if not binary or not os.path.isfile(binary) or not os.access(binary, os.X_OK):
            QMessageBox.warning(
                self,
                "Whisper Binary Missing",
                "Select a valid, executable whisper.cpp binary (whisper-cli).\n\n"
                "Install whisper.cpp or use Browse to locate the binary."
            )
            return

        model = self.current_model_path()
        if not model or not os.path.isfile(model):
            QMessageBox.warning(
                self,
                "Whisper Model Missing",
                "Select a Whisper model file (ggml-*.bin).\n\n"
                "Use 'Download Model...' to fetch one automatically."
            )
            return

        if self.vad_check.isChecked():
            vad_path = self.vad_edit.text().strip()
            if not vad_path or not os.path.isfile(vad_path):
                QMessageBox.warning(
                    self,
                    "VAD Model Missing",
                    "Voice Activity Detection is enabled but no valid VAD model was selected."
                )
                return

        locale = self._current_locale()
        if locale != "auto" and not is_proper_locale(locale):
            QMessageBox.warning(
                self,
                "Invalid Locale",
                "Choose a region- or script-specific locale (for example en-US or de-DE), "
                "or use Auto-detect."
            )
            return

        self._save_settings(self.get_config())
        super().accept()

    def get_config(self) -> dict:
        vad_enabled = self.vad_check.isChecked()
        return {
            "binary": self.binary_edit.text().strip(),
            "model": self.current_model_path(),
            "locale": self._current_locale(),
            "threads": self.threads_spin.value(),
            "use_gpu": self.gpu_check.isChecked(),
            "translate": self.translate_check.isChecked(),
            "max_len": self.max_len_spin.value(),
            "split_on_word": self.split_word_check.isChecked(),
            "vad_model": self.vad_edit.text().strip() if vad_enabled else "",
        }


# --- Multi-Resolution Waveform Extraction, Streaming & Disk Peak Cache ---

WAVEFORM_CACHE_VERSION = 1
WAVEFORM_CACHE_MAX_BYTES = 512 * 1024 * 1024  # 512 MB


def _get_waveform_cache_dir() -> str:
    xdg_cache = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = xdg_cache if xdg_cache else os.path.expanduser("~/.cache")
    return os.path.join(base, "subtitle-editor", "waveforms")


def _get_waveform_cache_path(filepath: str, sample_rate: int) -> str | None:
    try:
        real_path = os.path.realpath(filepath)
        st = os.stat(real_path)
    except OSError:
        return None
    key_raw = f"v{WAVEFORM_CACHE_VERSION}|{real_path}|{st.st_size}|{st.st_mtime_ns}|{sample_rate}"
    digest = hashlib.sha256(key_raw.encode("utf-8", errors="surrogateescape")).hexdigest()
    return os.path.join(_get_waveform_cache_dir(), f"{digest}.npz")


class WaveformData:
    def __init__(
        self,
        sample_rate: int,
        samples: np.ndarray,
        levels: list[tuple[int, np.ndarray, np.ndarray]],
        peak_abs: float = 1.0
    ):
        self.sample_rate = sample_rate
        self.samples = samples          # int16 1D
        self.levels = levels            # list of (bucket_size, mins_int16, maxs_int16)
        self.peak_abs = max(1.0, float(peak_abs))
        self.duration_sec = samples.size / float(sample_rate) if samples.size else 0.0


def _downsample_minmax_step(
    mins_in: np.ndarray,
    maxs_in: np.ndarray,
    factor: int
) -> tuple[np.ndarray, np.ndarray]:
    n = mins_in.size
    full = n // factor
    if full > 0:
        mins = mins_in[: full * factor].reshape(full, factor).min(axis=1)
        maxs = maxs_in[: full * factor].reshape(full, factor).max(axis=1)
    else:
        mins = np.empty(0, dtype=np.int16)
        maxs = np.empty(0, dtype=np.int16)
    rem = n % factor
    if rem > 0:
        tail_min = np.array([mins_in[full * factor :].min()], dtype=np.int16)
        tail_max = np.array([maxs_in[full * factor :].max()], dtype=np.int16)
        mins = np.concatenate([mins, tail_min])
        maxs = np.concatenate([maxs, tail_max])
    return mins.astype(np.int16, copy=False), maxs.astype(np.int16, copy=False)


def build_waveform_pyramid(
    samples: np.ndarray,
    sample_rate: int,
    peak_abs: float | None = None
) -> WaveformData:
    if peak_abs is None:
        if samples.size > 0:
            peak_abs = float(max(abs(int(samples.min())), abs(int(samples.max())), 1))
        else:
            peak_abs = 1.0

    levels: list[tuple[int, np.ndarray, np.ndarray]] = []
    cur_mins = samples
    cur_maxs = samples
    bucket_size = 1
    for factor in (10, 10, 10, 10):
        bucket_size *= factor
        if cur_mins.size < factor * 2:
            break
        cur_mins, cur_maxs = _downsample_minmax_step(cur_mins, cur_maxs, factor)
        levels.append((bucket_size, cur_mins, cur_maxs))
    return WaveformData(sample_rate=sample_rate, samples=samples, levels=levels, peak_abs=peak_abs)


def _load_waveform_cache(cache_path: str, sample_rate: int) -> WaveformData | None:
    if not os.path.isfile(cache_path):
        return None
    try:
        with np.load(cache_path, allow_pickle=False) as archive:
            if int(archive["version"]) != WAVEFORM_CACHE_VERSION:
                return None
            if int(archive["sample_rate"]) != sample_rate:
                return None
            samples = np.asarray(archive["samples"], dtype=np.int16)
            peak_abs = float(archive["peak_abs"])
            bucket_sizes = archive["bucket_sizes"]
            levels: list[tuple[int, np.ndarray, np.ndarray]] = []
            for idx, b_size in enumerate(bucket_sizes):
                mins = np.asarray(archive[f"min_{idx}"], dtype=np.int16)
                maxs = np.asarray(archive[f"max_{idx}"], dtype=np.int16)
                levels.append((int(b_size), mins, maxs))
        try:
            os.utime(cache_path, None)
        except OSError:
            pass
        return WaveformData(sample_rate=sample_rate, samples=samples, levels=levels, peak_abs=peak_abs)
    except Exception:
        try:
            os.remove(cache_path)
        except OSError:
            pass
        return None


def _evict_waveform_cache(cache_dir: str, max_bytes: int = WAVEFORM_CACHE_MAX_BYTES):
    try:
        entries = []
        total_size = 0
        for name in os.listdir(cache_dir):
            if not name.endswith(".npz"):
                continue
            full_path = os.path.join(cache_dir, name)
            try:
                st = os.stat(full_path)
                entries.append((st.st_mtime, st.st_size, full_path))
                total_size += st.st_size
            except OSError:
                continue
        if total_size <= max_bytes:
            return
        entries.sort(key=lambda item: item[0])
        for _mtime, size, path in entries:
            if total_size <= max_bytes:
                break
            try:
                os.remove(path)
                total_size -= size
            except OSError:
                pass
    except OSError:
        pass


def _save_waveform_cache(cache_path: str, data: WaveformData):
    cache_dir = os.path.dirname(cache_path)
    tmp_path = ""
    try:
        os.makedirs(cache_dir, exist_ok=True)
        payload: dict[str, np.ndarray] = {
            "version": np.array(WAVEFORM_CACHE_VERSION, dtype=np.int32),
            "sample_rate": np.array(data.sample_rate, dtype=np.int32),
            "peak_abs": np.array(data.peak_abs, dtype=np.float64),
            "samples": data.samples,
            "bucket_sizes": np.array([b for b, _, _ in data.levels], dtype=np.int32),
        }
        for idx, (_b_size, mins, maxs) in enumerate(data.levels):
            payload[f"min_{idx}"] = mins
            payload[f"max_{idx}"] = maxs

        fd, tmp_path = tempfile.mkstemp(prefix=".tmp_wf_", suffix=".npz", dir=cache_dir)
        os.close(fd)
        np.savez(tmp_path, **payload)
        os.replace(tmp_path, cache_path)
        tmp_path = ""
        _evict_waveform_cache(cache_dir)
    except Exception:
        if tmp_path and os.path.exists(tmp_path):
            try:
                os.remove(tmp_path)
            except OSError:
                pass


class WaveformWorker(QThread):
    waveform_progress = pyqtSignal(int, object)
    waveform_ready = pyqtSignal(int, object)
    waveform_failed = pyqtSignal(int, str, str)

    def __init__(self, request_id: int, filepath: str, sample_rate: int = 1000, parent=None):
        super().__init__(parent)
        self.request_id = request_id
        self.filepath = filepath
        self.sample_rate = sample_rate
        self._cancelled = False
        self._proc: subprocess.Popen | None = None

    def cancel(self):
        self._cancelled = True
        proc = self._proc
        if proc is not None and proc.poll() is None:
            try:
                proc.terminate()
            except OSError:
                pass

    def run(self):
        cache_path = _get_waveform_cache_path(self.filepath, self.sample_rate)
        if cache_path:
            cached = _load_waveform_cache(cache_path, self.sample_rate)
            if cached is not None and not self._cancelled:
                self.waveform_ready.emit(self.request_id, cached)
                return

        cmd = [
            "ffmpeg", "-v", "error",
            "-i", self.filepath,
            "-vn",
            "-ac", "1",
            "-ar", str(self.sample_rate),
            "-f", "s16le",
            "-"
        ]
        stderr_file = tempfile.TemporaryFile()
        sample_chunks: list[np.ndarray] = []
        running_peak = 1.0
        leftover = b""
        last_emit = time.monotonic()
        dirty = False

        try:
            try:
                proc = subprocess.Popen(
                    cmd,
                    stdout=subprocess.PIPE,
                    stderr=stderr_file
                )
                self._proc = proc
            except FileNotFoundError:
                if not self._cancelled:
                    self.waveform_failed.emit(
                        self.request_id,
                        "FFmpeg Missing",
                        "Could not find 'ffmpeg' in system PATH."
                    )
                return
            except OSError as e:
                if not self._cancelled:
                    self.waveform_failed.emit(
                        self.request_id,
                        "Audio Extraction Failed",
                        f"FFmpeg error:\n{e}"
                    )
                return

            try:
                assert proc.stdout is not None
                while not self._cancelled:
                    chunk = proc.stdout.read(16384)
                    if not chunk:
                        break
                    buf = leftover + chunk
                    usable_len = len(buf) - (len(buf) % 2)
                    leftover = buf[usable_len:]
                    if usable_len > 0:
                        arr = np.frombuffer(buf[:usable_len], dtype=np.int16).copy()
                        sample_chunks.append(arr)
                        c_peak = float(max(abs(int(arr.min())), abs(int(arr.max()))))
                        if c_peak > running_peak:
                            running_peak = c_peak
                        dirty = True

                    now = time.monotonic()
                    if dirty and (now - last_emit) >= 0.35 and not self._cancelled:
                        partial_samples = (
                            sample_chunks[0]
                            if len(sample_chunks) == 1
                            else np.concatenate(sample_chunks)
                        )
                        sample_chunks = [partial_samples]
                        partial_data = build_waveform_pyramid(
                            partial_samples,
                            self.sample_rate,
                            peak_abs=running_peak
                        )
                        if not self._cancelled:
                            self.waveform_progress.emit(self.request_id, partial_data)
                        last_emit = now
                        dirty = False

                if self._cancelled:
                    if proc.poll() is None:
                        try:
                            proc.kill()
                        except OSError:
                            pass
                    proc.wait()
                    return

                ret = proc.wait()
                if ret != 0:
                    stderr_file.seek(0)
                    err_msg = stderr_file.read().decode("utf-8", errors="ignore").strip() or f"Exit code {ret}"
                    self.waveform_failed.emit(
                        self.request_id,
                        "Audio Extraction Failed",
                        f"FFmpeg error:\n{err_msg}"
                    )
                    return
            finally:
                self._proc = None
                if proc.stdout is not None:
                    try:
                        proc.stdout.close()
                    except OSError:
                        pass
        finally:
            try:
                stderr_file.close()
            except OSError:
                pass

        if not sample_chunks:
            data = WaveformData(self.sample_rate, np.empty(0, dtype=np.int16), [], peak_abs=1.0)
            if not self._cancelled:
                self.waveform_ready.emit(self.request_id, data)
            return

        samples = (
            sample_chunks[0]
            if len(sample_chunks) == 1
            else np.concatenate(sample_chunks)
        )
        data = build_waveform_pyramid(samples, self.sample_rate, peak_abs=running_peak)
        if cache_path and not self._cancelled:
            _save_waveform_cache(cache_path, data)
        if not self._cancelled:
            self.waveform_ready.emit(self.request_id, data)


class SubtitleOverviewItem(pg.GraphicsObject):
    """Lightweight overview renderer for subtitle intervals when zoomed far out."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self._starts = np.empty(0, dtype=np.float64)
        self._ends = np.empty(0, dtype=np.float64)
        self._max_dur = 0.0
        self._bounding_rect = QRectF(0.0, -1.05, 1.0, 2.1)
        self._fill_brush = QBrush(QColor(33, 150, 243, 55))
        self._edge_pen = pg.mkPen("#2196f3", width=1)
        self.setZValue(1)
        self.setVisible(False)

    def set_subtitles(self, subtitles: list[dict]):
        self.prepareGeometryChange()
        if not subtitles:
            self._starts = np.empty(0, dtype=np.float64)
            self._ends = np.empty(0, dtype=np.float64)
            self._max_dur = 0.0
            self._bounding_rect = QRectF(0.0, -1.05, 1.0, 2.1)
            self.update()
            return

        ordered = sorted((float(s["start"]), float(s["end"])) for s in subtitles)
        self._starts = np.array([s for s, _ in ordered], dtype=np.float64)
        self._ends = np.array([e for _, e in ordered], dtype=np.float64)
        self._max_dur = float(np.max(np.maximum(0.0, self._ends - self._starts)))
        total_end = float(np.max(self._ends))
        self._bounding_rect = QRectF(0.0, -1.05, max(1.0, total_end), 2.1)
        self.update()

    def boundingRect(self) -> QRectF:
        return self._bounding_rect

    def paint(self, painter, option, widget=None):
        if self._starts.size == 0:
            return
        vb = self.getViewBox()
        if vb is not None:
            x_min, x_max = vb.viewRange()[0]
            px_w = max(1.0, float(vb.width()))
        else:
            x_min = option.exposedRect.left()
            x_max = option.exposedRect.right()
            px_w = 1000.0

        min_sec_w = (x_max - x_min) / px_w
        lo = int(np.searchsorted(self._starts, x_min - self._max_dur, side="left"))
        hi = int(np.searchsorted(self._starts, x_max, side="right"))
        if hi <= lo:
            return

        painter.setPen(self._edge_pen)
        painter.setBrush(self._fill_brush)

        for i in range(lo, hi):
            s = float(self._starts[i])
            e = float(self._ends[i])
            if e < x_min:
                continue
            w = max(e - s, min_sec_w)
            painter.drawRect(QRectF(s, -1.05, w, 2.1))


# --- libmpv Video Widget & Player Adapter (with QMediaPlayer fallback) ---

def _mpv_get_proc_address(_ctx, name) -> int:
    gl_ctx = QOpenGLContext.currentContext()
    if gl_ctx is None:
        return 0
    proc_name = name if isinstance(name, bytes) else str(name).encode("utf-8")
    addr = gl_ctx.getProcAddress(proc_name)
    return int(addr) if addr else 0


class MpvVideoWidget(QOpenGLWidget):
    _frame_needed = pyqtSignal()

    def __init__(self, mpv_instance, parent=None):
        super().__init__(parent)
        self._mpv = mpv_instance
        self._render_ctx = None
        self._gl_proc_fn = None
        self._frame_needed.connect(self.update, Qt.ConnectionType.QueuedConnection)

    def _on_mpv_update(self):
        self._frame_needed.emit()

    def initializeGL(self):
        if self._mpv is None or self._render_ctx is not None:
            return
        self._gl_proc_fn = mpv.MpvGlGetProcAddressFn(_mpv_get_proc_address)
        self._render_ctx = mpv.MpvRenderContext(
            self._mpv,
            "opengl",
            opengl_init_params={"get_proc_address": self._gl_proc_fn},
        )
        self._render_ctx.update_cb = self._on_mpv_update

    def paintGL(self):
        if self._render_ctx is not None:
            dpr = self.devicePixelRatioF()
            w = max(1, int(round(self.width() * dpr)))
            h = max(1, int(round(self.height() * dpr)))
            self._render_ctx.render(
                flip_y=True,
                opengl_fbo={"fbo": int(self.defaultFramebufferObject()), "w": w, "h": h},
            )

    def shutdown(self):
        if self._render_ctx is not None:
            self._render_ctx.update_cb = None
            self.makeCurrent()
            try:
                self._render_ctx.free()
            finally:
                self.doneCurrent()
            self._render_ctx = None


class MpvPlayerAdapter(QObject):
    """QMediaPlayer-compatible adapter backed by libmpv."""

    positionChanged = pyqtSignal(int)
    durationChanged = pyqtSignal(int)
    playbackStateChanged = pyqtSignal(object)

    _raw_pos_changed = pyqtSignal(int)
    _raw_duration_changed = pyqtSignal(int)
    _raw_pause_changed = pyqtSignal(bool)
    _raw_eof_changed = pyqtSignal(bool)
    _raw_idle_changed = pyqtSignal(bool)
    _raw_seeking_changed = pyqtSignal(bool)

    def __init__(self, parent=None):
        super().__init__(parent)
        if not HAS_MPV:
            raise RuntimeError("python-mpv / libmpv is not available.")

        # QApplication resets LC_NUMERIC to the system locale on Linux;
        # libmpv requires LC_NUMERIC="C" when mpv.MPV() is initialized.
        try:
            locale.setlocale(locale.LC_NUMERIC, "C")
        except Exception:
            pass

        self._mpv = mpv.MPV(
            vo="libmpv",
            hwdec="auto-safe",
            keep_open="yes",
            hr_seek="yes",
            cache="yes",
            demuxer_max_bytes="128MiB",
            demuxer_max_back_bytes="64MiB",
            audio_stream_silence="yes",
            audio_pitch_correction="yes",
            ytdl=False,
            osc=False,
            osd_level=0,
            input_default_bindings=False,
            input_vo_keyboard=False,
        )
        self.video_widget = MpvVideoWidget(self._mpv)

        self._position_ms = 0
        self._duration_ms = 0
        self._has_source = False
        self._paused = True
        self._eof = False
        self._idle = True
        self._playback_state = QMediaPlayer.PlaybackState.StoppedState
        self._shutting_down = False
        self._seeking_in_flight = False
        self._seek_target_ms = 0
        self._seek_guard_until = 0.0

        self._raw_pos_changed.connect(self._handle_pos_changed)
        self._raw_duration_changed.connect(self._handle_duration_changed)
        self._raw_pause_changed.connect(self._handle_pause_changed)
        self._raw_eof_changed.connect(self._handle_eof_changed)
        self._raw_idle_changed.connect(self._handle_idle_changed)
        self._raw_seeking_changed.connect(self._handle_seeking_changed)

        self._mpv.observe_property("time-pos", self._observe_time_pos)
        self._mpv.observe_property("duration", self._observe_duration)
        self._mpv.observe_property("pause", self._observe_pause)
        self._mpv.observe_property("eof-reached", self._observe_eof)
        self._mpv.observe_property("idle-active", self._observe_idle)
        self._mpv.observe_property("seeking", self._observe_seeking)

    def _observe_time_pos(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_pos_changed.emit(max(0, int(round(float(value) * 1000.0))))

    def _observe_duration(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_duration_changed.emit(max(0, int(round(float(value) * 1000.0))))

    def _observe_pause(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_pause_changed.emit(bool(value))

    def _observe_eof(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_eof_changed.emit(bool(value))

    def _observe_idle(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_idle_changed.emit(bool(value))

    def _observe_seeking(self, _name, value):
        if value is not None and not self._shutting_down:
            self._raw_seeking_changed.emit(bool(value))

    def _handle_seeking_changed(self, seeking: bool):
        if self._shutting_down:
            return
        if not seeking:
            self._seeking_in_flight = False
            self._seek_guard_until = 0.0

    def _handle_pos_changed(self, ms: int):
        if self._shutting_down:
            return
        if self._seeking_in_flight and time.monotonic() < self._seek_guard_until:
            if abs(ms - self._seek_target_ms) > 120:
                return
            self._seeking_in_flight = False
            self._seek_guard_until = 0.0
        self._position_ms = ms
        self.positionChanged.emit(ms)

    def _handle_duration_changed(self, ms: int):
        if self._shutting_down:
            return
        self._duration_ms = ms
        self.durationChanged.emit(ms)

    def _handle_pause_changed(self, paused: bool):
        self._paused = paused
        self._recompute_playback_state()

    def _handle_eof_changed(self, eof: bool):
        self._eof = eof
        self._recompute_playback_state()

    def _handle_idle_changed(self, idle: bool):
        self._idle = idle
        self._recompute_playback_state()

    def _recompute_playback_state(self):
        if self._shutting_down:
            return
        if not self._has_source or self._idle:
            new_state = QMediaPlayer.PlaybackState.StoppedState
        elif self._paused or self._eof:
            new_state = QMediaPlayer.PlaybackState.PausedState
        else:
            new_state = QMediaPlayer.PlaybackState.PlayingState

        if new_state != self._playback_state:
            self._playback_state = new_state
            self.playbackStateChanged.emit(new_state)

    def setSource(self, url: QUrl):
        path = url.toLocalFile() if url.isLocalFile() else url.toString()
        self._has_source = bool(path)
        self._position_ms = 0
        self._duration_ms = 0
        self._paused = True
        self._eof = False
        self._idle = not self._has_source
        self._seeking_in_flight = False
        self._seek_target_ms = 0
        self._seek_guard_until = 0.0
        self._mpv.pause = True
        if path:
            self._mpv.play(path)
        else:
            self._mpv.stop()
        self._recompute_playback_state()

    def play(self):
        if not self._has_source:
            return
        if self._eof:
            self._eof = False
            self._position_ms = 0
            self._seek_target_ms = 0
            self._seeking_in_flight = True
            self._seek_guard_until = time.monotonic() + 0.25
            try:
                self._mpv.seek(0, reference="absolute", precision="exact")
            except Exception:
                self._seeking_in_flight = False
        self._paused = False
        self._mpv.pause = False
        self._recompute_playback_state()

    def pause(self):
        self._paused = True
        self._mpv.pause = True
        self._recompute_playback_state()

    def position(self) -> int:
        return self._position_ms

    def setPosition(self, ms: int, exact: bool = True):
        if not self._has_source:
            return
        sec = max(0.0, ms / 1000.0)
        target_ms = int(round(sec * 1000.0))
        self._position_ms = target_ms
        self._eof = False
        self._seek_target_ms = target_ms
        self._seeking_in_flight = True
        self._seek_guard_until = time.monotonic() + 0.25
        precision = "exact" if exact else "keyframes"
        try:
            self._mpv.seek(sec, reference="absolute", precision=precision)
        except Exception:
            self._seeking_in_flight = False

    def playbackState(self) -> QMediaPlayer.PlaybackState:
        return self._playback_state

    def setPlaybackRate(self, rate: float):
        self._mpv.speed = max(0.25, min(4.0, float(rate)))

    def shutdown(self):
        if self._shutting_down:
            return
        self._shutting_down = True
        try:
            self.video_widget.shutdown()
        finally:
            try:
                self._mpv.terminate()
            except Exception:
                pass


# --- Main Application ---

class SubtitleEditor(QMainWindow):
    MAX_HISTORY = 100
    MAX_INTERACTIVE_REGIONS = 80
    DEFAULT_WAVEFORM_TITLE = (
        "Audio Waveform (Click or drag red line to seek · Click near blue line to snap · Drag blue line to re-time)"
    )
    TABLE_COLUMNS = ["Start (s)", "End (s)", "Subtitle Text", "Translation"]
    DEFAULT_VISIBLE_COLUMNS = [True, True, True, False]  # Translation hidden by default

    def __init__(self):
        super().__init__()
        self._player_backend_name = "QtMultimedia"
        self.resize(1100, 760)

        self.subtitles: list[dict] = []
        self._active_regions: dict[int, pg.LinearRegionItem] = {}
        self._sorted_intervals: list[tuple[float, float, int]] = []
        self._sorted_starts: list[float] = []
        self._max_sub_duration: float = 0.0
        self._dragging_region_idx: int | None = None

        self.media_path: str = ""
        self._updating_ui = False
        self._duration_sec = 0.0
        self._active_row = -1
        self._last_pos_sec = 0.0
        self._snap_radius_px: float = 10.0

        # Long-line warning state
        self._long_line_enabled: bool = True
        self._long_line_limit: int = 42
        self._long_line_count_mode: str = "subtitle"
        self._load_long_line_settings()

        # Playhead scrubbing & 60 Hz interpolation state
        self._dragging_playhead = False
        self._last_scrub_seek_at = 0.0
        self._anchor_pos_sec = 0.0
        self._anchor_time = time.monotonic()
        self._playhead_timer = QTimer(self)
        self._playhead_timer.setInterval(16)
        self._playhead_timer.timeout.connect(self._on_playhead_timer_tick)

        # Waveform state
        self._waveform_data: WaveformData | None = None
        self._waveform_duration_sec: float = 0.0
        self._waveform_slice_cache: tuple[float, float, float, int] | None = None
        self._waveform_worker: WaveformWorker | None = None
        self._retiring_waveform_workers: set[WaveformWorker] = set()
        self._waveform_request_id: int = 0
        self._reset_view_on_waveform: bool = False

        # Project locale metadata
        self.source_locale: str = ""
        self.translation_locale: str = ""

        # Undo / Redo state
        self._undo_stack: list[list[dict]] = []
        self._redo_stack: list[list[dict]] = []
        self._drag_start_snapshot: list[dict] | None = None
        self._column_actions: list[QAction] = []
        self._export_worker: MediaExportWorker | None = None
        self._whisper_worker: WhisperWorker | None = None
        self._translation_worker: TranslationWorker | None = None

        self._init_player()
        self.setWindowTitle(f"Subtitle Editor (PyQt6 + PyQtGraph + FFmpeg + {self._player_backend_name})")
        self._init_menu()
        self._init_ui()
        self._apply_theme_styles()
        self._update_undo_redo_actions()
        self._update_locale_menu_label()

        app = QApplication.instance()
        app.installEventFilter(self)
        app.paletteChanged.connect(self._apply_theme_styles)
        if hasattr(app.styleHints(), "colorSchemeChanged"):
            app.styleHints().colorSchemeChanged.connect(
                self._on_system_color_scheme_changed
            )

        self._closing = False
        self._theme_monitor_proc = None
        self._theme_monitor_buffer = ""
        self._theme_monitor_restart_timer = QTimer(self)
        self._theme_monitor_restart_timer.setSingleShot(True)
        self._theme_monitor_restart_timer.setInterval(1000)
        self._theme_monitor_restart_timer.timeout.connect(
            self._start_system_theme_monitor
        )
        self._theme_monitor_debounce = QTimer(self)
        self._theme_monitor_debounce.setSingleShot(True)
        self._theme_monitor_debounce.setInterval(50)
        self._theme_monitor_debounce.timeout.connect(
            self._on_system_color_scheme_changed
        )
        self._init_system_theme_monitor()

    def _init_system_theme_monitor(self):
        if not _gnome_family_desktop() or not shutil.which("gsettings"):
            return
        self._start_system_theme_monitor()

    def _start_system_theme_monitor(self):
        if self._closing or self._theme_monitor_proc is not None:
            return
        if not _gnome_family_desktop() or not shutil.which("gsettings"):
            return
        proc = QProcess(self)
        stdbuf = shutil.which("stdbuf")
        if stdbuf:
            proc.setProgram(stdbuf)
            proc.setArguments([
                "-oL", "gsettings", "monitor",
                "org.gnome.desktop.interface"
            ])
        else:
            proc.setProgram("gsettings")
            proc.setArguments([
                "monitor", "org.gnome.desktop.interface"
            ])
        proc.setProcessChannelMode(
            QProcess.ProcessChannelMode.MergedChannels
        )
        proc.readyReadStandardOutput.connect(self._on_theme_monitor_output)
        proc.finished.connect(self._on_theme_monitor_finished)
        proc.errorOccurred.connect(self._on_theme_monitor_error)
        self._theme_monitor_proc = proc
        self._theme_monitor_buffer = ""
        proc.start()

    def _on_theme_monitor_output(self):
        proc = self._theme_monitor_proc
        if proc is None:
            return
        data = bytes(proc.readAllStandardOutput()).decode(
            "utf-8", errors="ignore"
        )
        if not data:
            return
        self._theme_monitor_buffer += data
        while "\n" in self._theme_monitor_buffer:
            line, self._theme_monitor_buffer = (
                self._theme_monitor_buffer.split("\n", 1)
            )
            lowered = line.lower()
            if "color-scheme" in lowered or "gtk-theme" in lowered:
                self._theme_monitor_debounce.start()

    def _on_theme_monitor_finished(self, *_args):
        proc = self._theme_monitor_proc
        self._theme_monitor_proc = None
        if proc is not None:
            proc.deleteLater()
        if not self._closing:
            self._theme_monitor_restart_timer.start()

    def _on_theme_monitor_error(self, *_args):
        proc = self._theme_monitor_proc
        if proc is None:
            return
        if proc.error() == QProcess.ProcessError.FailedToStart:
            self._theme_monitor_proc = None
            proc.deleteLater()
            if not self._closing:
                self._theme_monitor_restart_timer.start()

    def _stop_system_theme_monitor(self):
        self._closing = True
        self._theme_monitor_restart_timer.stop()
        self._theme_monitor_debounce.stop()
        proc = self._theme_monitor_proc
        self._theme_monitor_proc = None
        if proc is not None:
            if proc.state() != QProcess.ProcessState.NotRunning:
                proc.terminate()
                if not proc.waitForFinished(500):
                    proc.kill()
                    proc.waitForFinished(500)
            proc.deleteLater()

    def _on_system_color_scheme_changed(self, *_args):
        if load_appearance_preference() != APPEARANCE_AUTO:
            return
        app = QApplication.instance()
        if app is not None:
            apply_appearance(app, APPEARANCE_AUTO, refresh_detection=True)

    def _apply_theme_styles(self):
        colors = get_theme_colors()
        apply_table_theme(self.table)
        self._apply_all_length_styles()
        self.time_label.setStyleSheet(
            f"font-family: monospace; font-size: 13px; color: {colors['muted_text']};"
        )
        self.lbl_find_count.setStyleSheet(
            f"color: {colors['muted_text']}; font-size: 12px; min-width: 42px;"
        )
        if 0 <= self._active_row < self.table.rowCount():
            row = self._active_row
            self._active_row = -1
            self._highlight_active_row(row)

    def _init_player(self):
        if HAS_MPV:
            try:
                adapter = MpvPlayerAdapter(parent=self)
                self.player = adapter
                self.video_widget = adapter.video_widget
                self._player_backend_name = "libmpv"
                self.player.positionChanged.connect(self._on_position_changed)
                self.player.durationChanged.connect(self._on_duration_changed)
                self.player.playbackStateChanged.connect(self._on_playback_state_changed)
                return
            except Exception:
                pass

        self.player = QMediaPlayer()
        self.audio_output = QAudioOutput()
        self.player.setAudioOutput(self.audio_output)
        self.video_widget = QVideoWidget()
        self.player.setVideoOutput(self.video_widget)
        self._player_backend_name = "QtMultimedia"
        self.player.positionChanged.connect(self._on_position_changed)
        self.player.durationChanged.connect(self._on_duration_changed)
        self.player.playbackStateChanged.connect(self._on_playback_state_changed)

    def _init_menu(self):
        # --- File Menu ---
        file_menu = self.menuBar().addMenu("&File")

        act_open_srt = QAction("Import SRT / JSON...", self)
        act_open_srt.setShortcut(QKeySequence("Ctrl+O"))
        act_open_srt.triggered.connect(self.load_srt)

        act_open_translation = QAction("Import Translation SRT...", self)
        act_open_translation.triggered.connect(self.load_translation_srt)

        act_open_media = QAction("Open Video / Audio...", self)
        act_open_media.setShortcut(QKeySequence("Ctrl+Shift+O"))
        act_open_media.triggered.connect(self.load_media)

        self.act_set_locales = QAction("Set Locales...", self)
        self.act_set_locales.triggered.connect(self.configure_locales)

        act_save_srt = QAction("Export SRT...", self)
        act_save_srt.setShortcut(QKeySequence("Ctrl+S"))
        act_save_srt.triggered.connect(self.save_srt)

        act_save_json = QAction("Export JSON...", self)
        act_save_json.setShortcut(QKeySequence("Ctrl+Shift+S"))
        act_save_json.triggered.connect(self.save_json)

        act_export_media = QAction("Export Media Clips...", self)
        act_export_media.triggered.connect(self.export_media_clips)

        file_menu.addAction(act_open_srt)
        file_menu.addAction(act_open_translation)
        file_menu.addAction(act_open_media)
        file_menu.addSeparator()
        file_menu.addAction(self.act_set_locales)
        file_menu.addSeparator()
        file_menu.addAction(act_save_srt)
        file_menu.addAction(act_save_json)
        file_menu.addAction(act_export_media)

        # --- Edit Menu ---
        edit_menu = self.menuBar().addMenu("&Edit")

        self.act_undo = QAction("Undo", self)
        self.act_undo.setShortcut(QKeySequence.StandardKey.Undo)
        self.act_undo.triggered.connect(self.undo)

        self.act_redo = QAction("Redo", self)
        self.act_redo.setShortcuts([
            QKeySequence.StandardKey.Redo,
            QKeySequence("Ctrl+Y"),
            QKeySequence("Ctrl+Shift+Z")
        ])
        self.act_redo.triggered.connect(self.redo)

        act_find = QAction("Find && Replace...", self)
        act_find.setShortcuts([
            QKeySequence.StandardKey.Find,
            QKeySequence("Ctrl+H")
        ])
        act_find.triggered.connect(self.show_find_bar)

        edit_menu.addAction(self.act_undo)
        edit_menu.addAction(self.act_redo)
        edit_menu.addSeparator()
        edit_menu.addAction(act_find)

        # --- View Menu (Organized by UI Pane) ---
        view_menu = self.menuBar().addMenu("&View")

        # 1. Left Pane: Preview Pane
        preview_menu = view_menu.addMenu("Preview Pane")

        self.act_preview_translation = QAction("Show Translation in Preview", self)
        self.act_preview_translation.setCheckable(True)
        self.act_preview_translation.setChecked(False)
        self.act_preview_translation.setToolTip("Display the translation on a second line in the preview overlay")
        self.act_preview_translation.toggled.connect(
            lambda _checked: self._on_position_changed(self.player.position())
        )
        preview_menu.addAction(self.act_preview_translation)

        # 2. Right Pane: Subtitle Table
        table_menu = view_menu.addMenu("Subtitle Table")

        self.act_word_wrap = QAction("Word Wrap", self)
        self.act_word_wrap.setCheckable(True)
        self.act_word_wrap.setChecked(True)
        self.act_word_wrap.setToolTip("Wrap long subtitle lines across multiple lines inside table cells")
        self.act_word_wrap.toggled.connect(self.set_table_word_wrap)
        table_menu.addAction(self.act_word_wrap)

        columns_menu = table_menu.addMenu("Columns")
        self._column_actions = []
        for col_idx, (col_name, default_vis) in enumerate(zip(self.TABLE_COLUMNS, self.DEFAULT_VISIBLE_COLUMNS)):
            act_col = QAction(col_name, self)
            act_col.setCheckable(True)
            act_col.setChecked(default_vis)
            act_col.toggled.connect(
                lambda checked, idx=col_idx: self.set_column_visible(idx, checked)
            )
            columns_menu.addAction(act_col)
            self._column_actions.append(act_col)

        # 3. Bottom Pane: Waveform Timeline
        waveform_menu = view_menu.addMenu("Waveform Timeline")

        self.act_snap = QAction("Snap to Boundaries", self)
        self.act_snap.setCheckable(True)
        self.act_snap.setChecked(True)
        self.act_snap.setToolTip("Snap playhead to start/end lines when clicking near them on the waveform")

        self.act_snap_radius = QAction(f"Snap Radius ({int(self._snap_radius_px)} px)...", self)
        self.act_snap_radius.triggered.connect(self.configure_snap_radius)

        waveform_menu.addAction(self.act_snap)
        waveform_menu.addAction(self.act_snap_radius)

        # --- Tools Menu ---
        tools_menu = self.menuBar().addMenu("&Tools")

        act_merge_short = QAction("Merge short lines...", self)
        act_merge_short.triggered.connect(self.open_merge_short_lines_dialog)

        act_whisper = QAction("Generate Subtitles (Whisper)...", self)
        act_whisper.setShortcut(QKeySequence("Ctrl+G"))
        act_whisper.triggered.connect(self.generate_subtitles_with_whisper)

        act_offset = QAction("Shift Subtitles (Offset)...", self)
        act_offset.setShortcut(QKeySequence("Ctrl+T"))
        act_offset.triggered.connect(self.open_offset_subtitles_dialog)

        act_extend = QAction("Extend Subtitle Durations...", self)
        act_extend.setShortcut(QKeySequence("Ctrl+E"))
        act_extend.triggered.connect(self.open_extend_subtitles_dialog)

        act_translate = QAction("Translate Subtitles...", self)
        act_translate.setShortcut(QKeySequence("Ctrl+Shift+T"))
        act_translate.triggered.connect(self.translate_subtitles)

        tools_menu.addAction(act_whisper)
        tools_menu.addSeparator()
        tools_menu.addAction(act_offset)
        tools_menu.addAction(act_extend)
        tools_menu.addAction(act_translate)
        tools_menu.addAction(act_merge_short)

        # --- Settings Menu ---
        settings_menu = self.menuBar().addMenu("&Settings")

        act_tts_settings = QAction("TTS...", self)
        act_tts_settings.setShortcut(QKeySequence("Ctrl+,"))
        act_tts_settings.triggered.connect(self.open_tts_settings_dialog)

        act_appearance = QAction("Appearance...", self)
        act_appearance.triggered.connect(self.open_appearance_dialog)

        act_editor_settings = QAction("Editor...", self)
        act_editor_settings.triggered.connect(self.open_editor_settings_dialog)

        settings_menu.addAction(act_tts_settings)
        settings_menu.addAction(act_appearance)
        settings_menu.addAction(act_editor_settings)

    def _load_long_line_settings(self):
        settings = _app_settings()
        value = settings.value("editor/long_line_warning_enabled", True)
        if isinstance(value, bool):
            self._long_line_enabled = value
        else:
            self._long_line_enabled = str(value).strip().lower() in (
                "1", "true", "yes", "on"
            )
        try:
            limit = int(settings.value("editor/line_length_limit", 42))
        except (TypeError, ValueError):
            limit = 42
        self._long_line_limit = max(1, min(500, limit))
        count_mode = str(
            settings.value("editor/line_length_count_mode", "subtitle") or "subtitle"
        ).strip().lower()
        self._long_line_count_mode = (
            count_mode
            if count_mode in ("subtitle", "translation", "both")
            else "subtitle"
        )

    def open_tts_settings_dialog(self):
        dlg = TTSSettingsDialog(self)
        dlg.exec()

    def open_appearance_dialog(self):
        dlg = AppearanceDialog(load_appearance_preference(), self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        preference = dlg.get_preference()
        save_appearance_preference(preference)
        clear_auto_theme_cache()
        app = QApplication.instance()
        if app is not None:
            apply_appearance(app, preference, refresh_detection=True)

    def open_editor_settings_dialog(self):
        dlg = EditorWarningsDialog(
            self._long_line_enabled,
            self._long_line_limit,
            self._long_line_count_mode,
            self
        )
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        values = dlg.get_settings()
        self._long_line_enabled = bool(values["enabled"])
        self._long_line_limit = max(1, min(500, int(values["limit"])))
        self._long_line_count_mode = str(values["count_mode"])
        if self._long_line_count_mode not in ("subtitle", "translation", "both"):
            self._long_line_count_mode = "subtitle"

        settings = _app_settings()
        settings.setValue(
            "editor/long_line_warning_enabled", self._long_line_enabled
        )
        settings.setValue("editor/line_length_limit", self._long_line_limit)
        settings.setValue(
            "editor/line_length_count_mode", self._long_line_count_mode
        )
        settings.remove("editor/line_length_scope")
        settings.remove("editor/line_length_highlight_target")
        settings.sync()
        self._apply_all_length_styles()

    def _update_locale_menu_label(self):
        src = self.source_locale or "unset"
        tr = self.translation_locale or "unset"
        self.act_set_locales.setText(f"Set Locales ({src} → {tr})...")

    def configure_locales(self) -> bool:
        dlg = LocaleMetadataDialog(self.source_locale, self.translation_locale, self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            self.source_locale, self.translation_locale = dlg.get_locales()
            self._update_locale_menu_label()
            return True
        return False

    def set_table_word_wrap(self, enabled: bool):
        self.table.setWordWrap(enabled)
        self.table.resizeRowsToContents()

    def set_column_visible(self, col_idx: int, visible: bool):
        if not visible:
            visible_count = sum(
                not self.table.isColumnHidden(c) for c in range(len(self.TABLE_COLUMNS))
            )
            if visible_count <= 1 and not self.table.isColumnHidden(col_idx):
                act = self._column_actions[col_idx]
                act.blockSignals(True)
                act.setChecked(True)
                act.blockSignals(False)
                return

        self.table.setColumnHidden(col_idx, not visible)
        if self.act_word_wrap.isChecked():
            self.table.resizeRowsToContents()

    def _on_table_header_context_menu(self, pos):
        menu = QMenu(self)
        for act in self._column_actions:
            menu.addAction(act)
        menu.addSeparator()
        menu.addAction(self.act_word_wrap)
        menu.exec(self.table.horizontalHeader().mapToGlobal(pos))

    def configure_snap_radius(self):
        val, ok = QInputDialog.getInt(
            self,
            "Snap Radius",
            "Boundary snap distance (pixels):",
            value=int(round(self._snap_radius_px)),
            min=1,
            max=50,
            step=1
        )
        if ok:
            self._snap_radius_px = float(val)
            self.act_snap_radius.setText(f"Snap Radius ({val} px)...")
            self.act_snap.setChecked(True)

    def _init_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        main_layout = QVBoxLayout(central)
        main_layout.setContentsMargins(8, 8, 8, 8)
        main_layout.setSpacing(8)

        # Upper Splitter: Left (Media + Transport) | Right (Subtitle List + Table Actions)
        top_splitter = QSplitter(Qt.Orientation.Horizontal)
        top_splitter.setChildrenCollapsible(False)

        # --- LEFT PANE: Video/Audio Preview + Subtitle Overlay + Transport Bar ---
        left_pane = QWidget()
        left_pane.setMinimumWidth(0)
        left_layout = QVBoxLayout(left_pane)
        left_layout.setContentsMargins(0, 0, 4, 0)
        left_layout.setSpacing(4)

        self.media_stack = QStackedWidget()
        self.media_stack.setMinimumWidth(0)

        self.audio_placeholder = QLabel("Import an SRT / JSON (Ctrl+O) or open Video / Audio (Ctrl+Shift+O)")
        self.audio_placeholder.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.audio_placeholder.setWordWrap(True)
        self.audio_placeholder.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Expanding)
        self.audio_placeholder.setStyleSheet(
            "background-color: #1e1e1e; color: #aaa; font-size: 14px; padding: 12px;"
        )

        self.media_stack.addWidget(self.video_widget)       # 0: video
        self.media_stack.addWidget(self.audio_placeholder)  # 1: audio-only
        self.media_stack.setCurrentIndex(1)

        self.sub_preview = QLabel("")
        self.sub_preview.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.sub_preview.setWordWrap(True)
        self.sub_preview.setMinimumWidth(0)
        self.sub_preview.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Fixed)
        self.sub_preview.setFixedHeight(64)
        self.sub_preview.setStyleSheet(
            "background-color: #111; color: #ffeb3b; font-size: 15px; font-weight: bold; padding: 6px;"
        )

        # --- Transport Bar: [Prev] [Play/Pause] [Next] | Auto-Scroll | Auto-Pause | Speed | Clock ---
        transport_bar = QHBoxLayout()
        transport_bar.setContentsMargins(0, 4, 0, 2)
        transport_bar.setSpacing(6)

        self.btn_prev = QPushButton()
        self.btn_prev.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_MediaSkipBackward))
        self.btn_prev.setIconSize(QSize(16, 16))
        self.btn_prev.setFixedSize(34, 32)
        self.btn_prev.setToolTip("Previous Line / Restart Current Line ([)")
        self.btn_prev.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.btn_prev.clicked.connect(self.prev_subtitle)

        self.btn_play = QPushButton()
        self.btn_play.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_MediaPlay))
        self.btn_play.setIconSize(QSize(18, 18))
        self.btn_play.setFixedSize(46, 32)
        self.btn_play.setToolTip("Play / Pause (Space)")
        self.btn_play.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.btn_play.setStyleSheet(
            "QPushButton { background-color: #2196f3; border: none; border-radius: 4px; }"
            "QPushButton:hover { background-color: #1e88e5; }"
            "QPushButton:pressed { background-color: #1565c0; }"
        )
        self.btn_play.clicked.connect(self.toggle_play)

        self.btn_next = QPushButton()
        self.btn_next.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_MediaSkipForward))
        self.btn_next.setIconSize(QSize(16, 16))
        self.btn_next.setFixedSize(34, 32)
        self.btn_next.setToolTip("Next Subtitle Line (])")
        self.btn_next.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.btn_next.clicked.connect(self.next_subtitle)

        self.chk_auto_scroll = QCheckBox("Auto-Scroll")
        self.chk_auto_scroll.setChecked(True)
        self.chk_auto_scroll.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.chk_auto_scroll.setToolTip("Follow the playhead automatically in the waveform and subtitle table")

        self.chk_auto_pause = QCheckBox("Auto-Pause")
        self.chk_auto_pause.setChecked(False)
        self.chk_auto_pause.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.chk_auto_pause.setToolTip("Pause playback automatically at the end of each subtitle line")

        self.combo_speed = QComboBox()
        self.combo_speed.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.combo_speed.setToolTip("Playback Speed")
        for rate in (0.5, 0.75, 1.0, 1.25, 1.5, 2.0):
            self.combo_speed.addItem(f"{rate:g}x", rate)
        self.combo_speed.setCurrentIndex(2)  # 1.0x
        self.combo_speed.currentIndexChanged.connect(
            lambda _idx: self.player.setPlaybackRate(float(self.combo_speed.currentData()))
        )

        self.time_label = QLabel("00:00.00 / 00:00.00")

        transport_bar.addWidget(self.btn_prev)
        transport_bar.addWidget(self.btn_play)
        transport_bar.addWidget(self.btn_next)
        transport_bar.addSpacing(8)
        transport_bar.addWidget(self.chk_auto_scroll)
        transport_bar.addSpacing(4)
        transport_bar.addWidget(self.chk_auto_pause)
        transport_bar.addSpacing(4)
        transport_bar.addWidget(self.combo_speed)
        transport_bar.addStretch()
        transport_bar.addWidget(self.time_label)

        left_layout.addWidget(self.media_stack, stretch=1)
        left_layout.addWidget(self.sub_preview)
        left_layout.addLayout(transport_bar)

        # --- RIGHT PANE: Contextual Subtitle Actions + Find/Replace + Table ---
        right_pane = QWidget()
        right_pane.setMinimumWidth(0)
        right_layout = QVBoxLayout(right_pane)
        right_layout.setContentsMargins(4, 0, 0, 0)
        right_layout.setSpacing(4)

        sub_toolbar = QHBoxLayout()
        btn_add_sub = QPushButton("+ Add at Playhead")
        btn_del_sub = QPushButton("- Delete Selected")
        btn_add_sub.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        btn_del_sub.setFocusPolicy(Qt.FocusPolicy.NoFocus)

        btn_add_sub.clicked.connect(self.add_subtitle)
        btn_del_sub.clicked.connect(self.delete_subtitle)

        sub_toolbar.addWidget(btn_add_sub)
        sub_toolbar.addWidget(btn_del_sub)
        sub_toolbar.addStretch()

        # Collapsible Find & Replace Bar (opened via Edit -> Find & Replace... / Ctrl+F)
        self.find_bar = QFrame()
        self.find_bar.setFrameShape(QFrame.Shape.StyledPanel)
        self.find_bar.setVisible(False)
        find_bar_layout = QVBoxLayout(self.find_bar)
        find_bar_layout.setContentsMargins(6, 6, 6, 6)
        find_bar_layout.setSpacing(4)

        find_row = QHBoxLayout()
        find_row.setSpacing(4)
        self.input_find = QLineEdit()
        self.input_find.setPlaceholderText("Find text...")
        self.input_find.textChanged.connect(self._on_find_text_changed)
        self.input_find.returnPressed.connect(self.find_next)

        self.chk_match_case = QCheckBox("Aa")
        self.chk_match_case.setToolTip("Match Case")
        self.chk_match_case.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.chk_match_case.toggled.connect(self._on_find_text_changed)

        self.lbl_find_count = QLabel("0 / 0")
        self.lbl_find_count.setAlignment(Qt.AlignmentFlag.AlignCenter)

        btn_find_prev = QPushButton("Prev")
        btn_find_next = QPushButton("Next")
        btn_close_find = QPushButton("×")
        btn_close_find.setFixedWidth(26)
        btn_close_find.setToolTip("Close Find & Replace (Esc)")

        for btn in (btn_find_prev, btn_find_next, btn_close_find):
            btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)

        btn_find_prev.clicked.connect(self.find_prev)
        btn_find_next.clicked.connect(self.find_next)
        btn_close_find.clicked.connect(self.hide_find_bar)

        find_row.addWidget(self.input_find, stretch=1)
        find_row.addWidget(self.chk_match_case)
        find_row.addWidget(self.lbl_find_count)
        find_row.addWidget(btn_find_prev)
        find_row.addWidget(btn_find_next)
        find_row.addWidget(btn_close_find)

        replace_row = QHBoxLayout()
        replace_row.setSpacing(4)
        self.input_replace = QLineEdit()
        self.input_replace.setPlaceholderText("Replace with...")
        self.input_replace.returnPressed.connect(self.replace_current)

        btn_replace = QPushButton("Replace")
        btn_replace_all = QPushButton("Replace All")
        btn_replace.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        btn_replace_all.setFocusPolicy(Qt.FocusPolicy.NoFocus)

        btn_replace.clicked.connect(self.replace_current)
        btn_replace_all.clicked.connect(self.replace_all)

        replace_row.addWidget(self.input_replace, stretch=1)
        replace_row.addWidget(btn_replace)
        replace_row.addWidget(btn_replace_all)

        find_bar_layout.addLayout(find_row)
        find_bar_layout.addLayout(replace_row)

        self.table = QTableWidget(0, len(self.TABLE_COLUMNS))
        self.table.setHorizontalHeaderLabels(self.TABLE_COLUMNS)
        header = self.table.horizontalHeader()
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        header.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        header.customContextMenuRequested.connect(self._on_table_header_context_menu)

        for col_idx, default_vis in enumerate(self.DEFAULT_VISIBLE_COLUMNS):
            self.table.setColumnHidden(col_idx, not default_vis)

        self.table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.table.setWordWrap(self.act_word_wrap.isChecked())
        self.table.cellChanged.connect(self._on_table_cell_changed)
        self.table.cellClicked.connect(self._on_table_row_clicked)

        right_layout.addLayout(sub_toolbar)
        right_layout.addWidget(self.find_bar)
        right_layout.addWidget(self.table, stretch=1)

        top_splitter.addWidget(left_pane)
        top_splitter.addWidget(right_pane)
        top_splitter.setSizes([560, 540])

        main_layout.addWidget(top_splitter, stretch=3)

        # --- BOTTOM PANE: Waveform Timeline ---
        pg.setConfigOptions(antialias=False)
        self.plot_widget = pg.PlotWidget(title=self.DEFAULT_WAVEFORM_TITLE)
        self.plot_widget.setLabel("bottom", "Time", units="s")
        self.plot_widget.hideAxis("left")
        self.plot_widget.setMouseEnabled(x=True, y=False)
        self.plot_widget.enableAutoRange(x=False, y=False)
        self.plot_widget.setYRange(-1.05, 1.05)

        self.plot_widget.viewport().installEventFilter(self)

        self.waveform_curve = self.plot_widget.plot(pen=pg.mkPen("#4caf50", width=1))
        self.waveform_curve.setZValue(0)

        self.subtitle_overview = SubtitleOverviewItem()
        self.plot_widget.addItem(self.subtitle_overview)

        self.playhead = pg.InfiniteLine(
            pos=0,
            angle=90,
            movable=True,
            bounds=[0.0, None],
            pen=pg.mkPen("#ff5252", width=2),
            hoverPen=pg.mkPen("#ff8a80", width=4),
        )
        self.playhead.setZValue(10)
        self.playhead.sigDragged.connect(self._on_playhead_dragged)
        self.playhead.sigPositionChangeFinished.connect(self._on_playhead_drag_finished)
        self.plot_widget.addItem(self.playhead)
        self.plot_widget.getViewBox().sigXRangeChanged.connect(self._on_waveform_range_changed)
        self.plot_widget.scene().sigMouseClicked.connect(self._on_waveform_clicked)

        main_layout.addWidget(self.plot_widget, stretch=1)

    # --- Tools: Merge Short Lines Dialog ---

    def open_offset_subtitles_dialog(self):
        if not self.subtitles:
            QMessageBox.information(
                self, "Shift Subtitles",
                "Load or create subtitle lines first."
            )
            return

        selected_rows = sorted({
            index.row() for index in self.table.selectionModel().selectedRows()
        })
        dlg = OffsetSubtitlesDialog(self.subtitles, selected_rows, self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return

        result = dlg.get_result()
        if result != self.subtitles:
            self._push_undo_snapshot()
            self.subtitles = result
            self._rebuild_table_and_regions()
            self._update_find_counter()

    def open_extend_subtitles_dialog(self):
        if not self.subtitles:
            QMessageBox.information(
                self, "Extend Subtitle Durations",
                "Load or create subtitle lines first."
            )
            return

        selected_rows = sorted({
            index.row() for index in self.table.selectionModel().selectedRows()
        })
        media_duration = max(self._duration_sec, self._waveform_duration_sec)
        dlg = ExtendSubtitlesDialog(
            self.subtitles, selected_rows, media_duration, self
        )
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return

        result = dlg.get_result()
        if result != self.subtitles:
            self._push_undo_snapshot()
            self.subtitles = result
            self._rebuild_table_and_regions()
            self._update_find_counter()

    def open_merge_short_lines_dialog(self):
        if len(self.subtitles) < 2:
            QMessageBox.information(
                self, "Merge Short Lines", "Load or create at least 2 subtitle lines first."
            )
            return

        dlg = MergeShortLinesDialog(self.subtitles, self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            if dlg.merged_result != self.subtitles:
                self._push_undo_snapshot()
                self.subtitles = dlg.merged_result
                self._rebuild_table_and_regions()
                self._update_find_counter()

    # --- Find & Replace Logic ---

    def show_find_bar(self):
        self.find_bar.setVisible(True)
        row = self.table.currentRow()
        if not self.input_find.text() and 0 <= row < len(self.subtitles):
            self.input_find.setText(self.subtitles[row]["text"])
        self.input_find.setFocus()
        self.input_find.selectAll()
        self._update_find_counter()

    def hide_find_bar(self):
        self.find_bar.setVisible(False)
        self.table.setFocus()

    def _searchable_fields(self) -> tuple[str, ...]:
        if not self.table.isColumnHidden(3):
            return ("text", "translation")
        return ("text",)

    def _matching_rows(self) -> list[int]:
        query = self.input_find.text()
        if not query:
            return []
        fields = self._searchable_fields()
        if self.chk_match_case.isChecked():
            return [
                i for i, sub in enumerate(self.subtitles)
                if any(query in sub.get(f, "") for f in fields)
            ]
        q_lower = query.lower()
        return [
            i for i, sub in enumerate(self.subtitles)
            if any(q_lower in sub.get(f, "").lower() for f in fields)
        ]

    def _update_find_counter(self):
        matches = self._matching_rows()
        if not matches:
            self.lbl_find_count.setText("0 / 0")
            return
        cur_row = self.table.currentRow()
        pos = (matches.index(cur_row) + 1) if cur_row in matches else 0
        self.lbl_find_count.setText(f"{pos} / {len(matches)}")

    def _select_match_row(self, row: int):
        self.table.selectRow(row)
        first_visible_col = next(
            (c for c in range(len(self.TABLE_COLUMNS)) if not self.table.isColumnHidden(c)),
            0
        )
        self.table.scrollToItem(
            self.table.item(row, first_visible_col),
            QAbstractItemView.ScrollHint.EnsureVisible
        )
        self._seek_to(self.subtitles[row]["start"])
        self._update_find_counter()

    def _on_find_text_changed(self):
        matches = self._matching_rows()
        if not matches:
            self._update_find_counter()
            return
        cur_row = self.table.currentRow()
        target = next((r for r in matches if r >= max(0, cur_row)), matches[0])
        self._select_match_row(target)

    def find_next(self):
        matches = self._matching_rows()
        if not matches:
            self._update_find_counter()
            return
        cur_row = self.table.currentRow()
        next_matches = [r for r in matches if r > cur_row]
        target = next_matches[0] if next_matches else matches[0]
        self._select_match_row(target)

    def find_prev(self):
        matches = self._matching_rows()
        if not matches:
            self._update_find_counter()
            return
        cur_row = self.table.currentRow()
        prev_matches = [r for r in matches if r < cur_row]
        target = prev_matches[-1] if prev_matches else matches[-1]
        self._select_match_row(target)

    def _replace_in_text(self, text: str, query: str, replacement: str) -> str:
        if self.chk_match_case.isChecked():
            return text.replace(query, replacement)
        return re.sub(re.escape(query), lambda _: replacement, text, flags=re.IGNORECASE)

    def replace_current(self):
        query = self.input_find.text()
        if not query:
            return
        matches = self._matching_rows()
        if not matches:
            return

        cur_row = self.table.currentRow()
        if cur_row not in matches:
            self._select_match_row(matches[0])
            return

        replacement = self.input_replace.text()
        fields = self._searchable_fields()
        prev_snapshot = copy.deepcopy(self.subtitles)
        changed = False

        self._updating_ui = True
        for field in fields:
            old_val = self.subtitles[cur_row].get(field, "")
            new_val = self._replace_in_text(old_val, query, replacement)
            if new_val != old_val:
                self.subtitles[cur_row][field] = new_val
                col = 2 if field == "text" else 3
                self.table.item(cur_row, col).setText(new_val)
                changed = True
        self._updating_ui = False

        if changed:
            self._push_undo_snapshot(prev_snapshot)
            if self.act_word_wrap.isChecked():
                self.table.resizeRowsToContents()
            self._apply_row_length_style(cur_row)
            self._on_position_changed(self.player.position())

        self.find_next()

    def replace_all(self):
        query = self.input_find.text()
        if not query:
            return
        matches = self._matching_rows()
        if not matches:
            return

        replacement = self.input_replace.text()
        fields = self._searchable_fields()
        prev_snapshot = copy.deepcopy(self.subtitles)
        changed = False

        self._updating_ui = True
        for row in matches:
            for field in fields:
                old_val = self.subtitles[row].get(field, "")
                new_val = self._replace_in_text(old_val, query, replacement)
                if new_val != old_val:
                    self.subtitles[row][field] = new_val
                    col = 2 if field == "text" else 3
                    self.table.item(row, col).setText(new_val)
                    changed = True
        self._updating_ui = False

        if changed:
            self._push_undo_snapshot(prev_snapshot)
            if self.act_word_wrap.isChecked():
                self.table.resizeRowsToContents()
            self._apply_all_length_styles()
            self._on_position_changed(self.player.position())
        self._update_find_counter()

    # --- Undo / Redo History Management ---

    def _push_undo_snapshot(self, snapshot: list[dict] | None = None):
        state = copy.deepcopy(snapshot if snapshot is not None else self.subtitles)
        if self._undo_stack and self._undo_stack[-1] == state:
            return
        self._undo_stack.append(state)
        if len(self._undo_stack) > self.MAX_HISTORY:
            self._undo_stack.pop(0)
        self._redo_stack.clear()
        self._update_undo_redo_actions()

    def _update_undo_redo_actions(self):
        self.act_undo.setEnabled(len(self._undo_stack) > 0)
        self.act_redo.setEnabled(len(self._redo_stack) > 0)

    def _finish_table_edit(self):
        if self.table.state() == QAbstractItemView.State.EditingState:
            focus_widget = QApplication.focusWidget()
            if focus_widget is not None and focus_widget is not self.table:
                focus_widget.clearFocus()
            self.table.setFocus()

    def undo(self):
        if not self._undo_stack:
            return
        self._finish_table_edit()

        self._redo_stack.append(copy.deepcopy(self.subtitles))
        self.subtitles = self._undo_stack.pop()
        self._drag_start_snapshot = None
        self._rebuild_table_and_regions()
        self._update_undo_redo_actions()
        self._update_find_counter()

    def redo(self):
        if not self._redo_stack:
            return
        self._finish_table_edit()

        self._undo_stack.append(copy.deepcopy(self.subtitles))
        self.subtitles = self._redo_stack.pop()
        self._drag_start_snapshot = None
        self._rebuild_table_and_regions()
        self._update_undo_redo_actions()
        self._update_find_counter()

    # --- Global Shortcuts & Trackpad/Wheel Event Handling ---

    def eventFilter(self, obj, event):
        if obj is self.plot_widget.viewport():
            if event.type() == QEvent.Type.Wheel:
                self._handle_waveform_wheel(event)
                return True
            if event.type() == QEvent.Type.Resize:
                self._update_waveform_slice(force=True)
                self._sync_visible_regions()

        if event.type() == QEvent.Type.KeyPress:
            if event.key() == Qt.Key.Key_Escape and self.find_bar.isVisible():
                self.hide_find_bar()
                return True

            focus_widget = QApplication.focusWidget()
            if isinstance(focus_widget, (QLineEdit, QTextEdit, QPlainTextEdit)):
                return super().eventFilter(obj, event)

            key = event.key()
            if key == Qt.Key.Key_Space:
                if not event.isAutoRepeat():
                    self.toggle_play()
                return True
            elif key == Qt.Key.Key_BracketLeft:
                self.prev_subtitle()
                return True
            elif key == Qt.Key.Key_BracketRight:
                self.next_subtitle()
                return True

        return super().eventFilter(obj, event)

    def closeEvent(self, event):
        self._stop_system_theme_monitor()
        self._playhead_timer.stop()
        self._cancel_waveform_worker()
        for worker in list(self._retiring_waveform_workers):
            worker.cancel()
            worker.wait(2000)
        if self._export_worker is not None and self._export_worker.isRunning():
            self._export_worker.cancel()
            self._export_worker.wait(2000)
        if self._whisper_worker is not None and self._whisper_worker.isRunning():
            self._whisper_worker.cancel()
            self._whisper_worker.wait(3000)
        if self._translation_worker is not None and self._translation_worker.isRunning():
            self._translation_worker.cancel()
            self._translation_worker.wait(5000)
        if hasattr(self.player, "shutdown"):
            self.player.shutdown()
        super().closeEvent(event)

    def _handle_waveform_wheel(self, event):
        pixel_delta = event.pixelDelta()
        angle_delta = event.angleDelta()

        if not pixel_delta.isNull():
            dx, dy = pixel_delta.x(), pixel_delta.y()
            scale_unit = 150.0
        else:
            dx, dy = angle_delta.x(), angle_delta.y()
            scale_unit = 120.0

        if dx == 0 and dy == 0:
            return

        vb = self.plot_widget.getViewBox()
        x_min, x_max = vb.viewRange()[0]
        span = x_max - x_min
        if span <= 0:
            return

        self._reset_view_on_waveform = False
        if abs(dx) > abs(dy):
            shift = -(dx / scale_unit) * (span * 0.25)
            new_min = max(0.0, x_min + shift)
            vb.setXRange(new_min, new_min + span, padding=0)
            self._on_user_panned()
        else:
            step = dy / scale_unit
            zoom_factor = 0.85 ** step
            scene_pos = self.plot_widget.mapToScene(event.position().toPoint())
            mouse_point = vb.mapSceneToView(scene_pos)
            vb.scaleBy(x=zoom_factor, y=1.0, center=mouse_point)

        event.accept()

    # --- Media & FFmpeg Audio Extraction ---

    def load_media(self):
        file_filter = (
            "Media Files (*.mp4 *.mkv *.mov *.avi *.webm *.mp3 *.wav *.flac *.ogg *.m4a *.aac *.opus);;"
            "Video Files (*.mp4 *.mkv *.mov *.avi *.webm);;"
            "Audio Files (*.mp3 *.wav *.flac *.ogg *.m4a *.aac *.opus)"
        )
        path, _ = QFileDialog.getOpenFileName(self, "Open Video or Audio", "", file_filter)
        if path:
            self._load_media_from_path(path)

    def _load_media_from_path(self, path: str):
        self.media_path = path
        ext = os.path.splitext(path)[1].lower()
        if ext in AUDIO_EXTENSIONS:
            self.audio_placeholder.setText(f"Audio Track:\n{os.path.basename(path)}")
            self.media_stack.setCurrentIndex(1)
        else:
            self.media_stack.setCurrentIndex(0)

        self._last_pos_sec = 0.0
        self._waveform_data = None
        self._waveform_duration_sec = 0.0
        self._waveform_slice_cache = None
        self._reset_view_on_waveform = True
        self.waveform_curve.setData([], [])
        self.plot_widget.setXRange(0.0, 20.0, padding=0)

        self.setWindowTitle(f"Subtitle Editor — {os.path.basename(path)}")
        self.player.setSource(QUrl.fromLocalFile(path))
        self._extract_waveform_with_ffmpeg(path)

    def _find_matching_media(self, srt_path: str) -> str | None:
        folder = os.path.dirname(srt_path)
        stem = os.path.splitext(os.path.basename(srt_path))[0]
        if not folder or not os.path.isdir(folder):
            return None

        video_match = None
        audio_match = None
        for entry in os.listdir(folder):
            entry_stem, entry_ext = os.path.splitext(entry)
            if entry_stem == stem:
                ext_lower = entry_ext.lower()
                if ext_lower in VIDEO_EXTENSIONS and video_match is None:
                    video_match = os.path.join(folder, entry)
                elif ext_lower in AUDIO_EXTENSIONS and audio_match is None:
                    audio_match = os.path.join(folder, entry)

        return video_match or audio_match

    def _cancel_waveform_worker(self):
        worker = self._waveform_worker
        if worker is None:
            return
        self._waveform_worker = None
        worker.cancel()
        if worker.isRunning():
            self._retiring_waveform_workers.add(worker)
            worker.finished.connect(
                lambda w=worker: self._retiring_waveform_workers.discard(w)
            )

    def _extract_waveform_with_ffmpeg(self, filepath: str, sample_rate: int = 1000):
        self._cancel_waveform_worker()
        self._waveform_request_id += 1
        req_id = self._waveform_request_id

        self.plot_widget.setTitle("Audio Waveform — Extracting audio waveform...")
        worker = WaveformWorker(req_id, filepath, sample_rate=sample_rate, parent=self)
        worker.waveform_progress.connect(self._on_waveform_progress)
        worker.waveform_ready.connect(self._on_waveform_ready)
        worker.waveform_failed.connect(self._on_waveform_failed)
        self._waveform_worker = worker
        worker.start()

    def _on_waveform_progress(self, request_id: int, data: WaveformData):
        if request_id != self._waveform_request_id:
            return
        self._waveform_data = data
        self._waveform_duration_sec = data.duration_sec
        self._waveform_slice_cache = None

        if self._duration_sec > 0:
            pct = min(99, int(round(100.0 * data.duration_sec / self._duration_sec)))
            self.plot_widget.setTitle(
                f"Audio Waveform — Decoding {pct}% ({format_display_time(data.duration_sec)})..."
            )
        else:
            self.plot_widget.setTitle(
                f"Audio Waveform — Decoding ({format_display_time(data.duration_sec)})..."
            )

        if self._reset_view_on_waveform and data.duration_sec > 0:
            if self._duration_sec <= 0:
                self.plot_widget.setXRange(0, min(20.0, data.duration_sec), padding=0)
            if data.duration_sec >= 20.0:
                self._reset_view_on_waveform = False
        self._update_waveform_slice(force=True)

    def _on_waveform_ready(self, request_id: int, data: WaveformData):
        if request_id != self._waveform_request_id:
            return
        self._waveform_worker = None
        self._waveform_data = data
        self._waveform_duration_sec = data.duration_sec
        self._waveform_slice_cache = None
        self.plot_widget.setTitle(self.DEFAULT_WAVEFORM_TITLE)

        if data.samples.size == 0:
            self.waveform_curve.setData([], [])
            return

        if self._reset_view_on_waveform and data.duration_sec > 0:
            self._reset_view_on_waveform = False
            self.plot_widget.setXRange(0, min(20.0, data.duration_sec), padding=0)
        self._update_waveform_slice(force=True)

    def _on_waveform_failed(self, request_id: int, title: str, message: str):
        if request_id != self._waveform_request_id:
            return
        self._waveform_worker = None
        self.plot_widget.setTitle(self.DEFAULT_WAVEFORM_TITLE)
        if title == "FFmpeg Missing":
            QMessageBox.critical(self, title, message)
        else:
            QMessageBox.warning(self, title, message)

    def _on_waveform_range_changed(self, _vb, _range):
        self._update_waveform_slice()
        self._sync_visible_regions()

    def _update_waveform_slice(self, force: bool = False):
        if self._waveform_data is None or self._waveform_data.samples.size == 0:
            return

        vb = self.plot_widget.getViewBox()
        x_min, x_max = vb.viewRange()[0]
        span = max(1e-6, x_max - x_min)
        width_px = max(200, int(self.plot_widget.viewport().width()))
        dur = self._waveform_data.duration_sec

        if not force and self._waveform_slice_cache is not None:
            c_x0, c_x1, c_span, c_width = self._waveform_slice_cache
            covers_left = (x_min >= c_x0) or (c_x0 <= 0.0)
            covers_right = (x_max <= c_x1) or (c_x1 >= dur)
            span_ratio = abs(span - c_span) / max(c_span, 1e-9)
            width_ratio = abs(width_px - c_width) / max(c_width, 1)
            if covers_left and covers_right and span_ratio < 0.15 and width_ratio < 0.25:
                return

        margin = span * 0.5
        slice_x0 = max(0.0, x_min - margin)
        slice_x1 = min(dur, x_max + margin)
        if slice_x1 <= slice_x0:
            self.waveform_curve.setData([], [])
            self._waveform_slice_cache = (slice_x0, slice_x1, span, width_px)
            return

        sr = self._waveform_data.sample_rate
        norm_scale = np.float32(1.0 / (self._waveform_data.peak_abs or 1.0))
        visible_dur = max(1e-6, min(dur, x_max) - max(0.0, x_min))
        visible_samples = visible_dur * sr
        target_visible_buckets = width_px * 2

        chosen_level = None
        if visible_samples > target_visible_buckets and self._waveform_data.levels:
            for bucket_size, mins, maxs in self._waveform_data.levels:
                chosen_level = (bucket_size, mins, maxs)
                if (visible_samples / bucket_size) <= target_visible_buckets:
                    break

        if chosen_level is None:
            n = self._waveform_data.samples.size
            i0 = max(0, int(np.floor(slice_x0 * sr)) - 1)
            i1 = min(n, int(np.ceil(slice_x1 * sr)) + 2)
            y = self._waveform_data.samples[i0:i1].astype(np.float32) * norm_scale
            x = np.arange(i0, i1, dtype=np.float64) / float(sr)
            self.waveform_curve.setData(x, y)
        else:
            bucket_size, mins, maxs = chosen_level
            dt = bucket_size / float(sr)
            m = mins.size
            b0 = max(0, int(np.floor(slice_x0 / dt)) - 1)
            b1 = min(m, int(np.ceil(slice_x1 / dt)) + 2)
            k_len = b1 - b0
            if k_len <= 0:
                self.waveform_curve.setData([], [])
            else:
                x_centers = np.minimum(
                    (np.arange(b0, b1, dtype=np.float64) + 0.5) * dt,
                    dur
                )
                x = np.repeat(x_centers, 2)
                y = np.empty(k_len * 2, dtype=np.float32)
                y[0::2] = mins[b0:b1].astype(np.float32) * norm_scale
                y[1::2] = maxs[b0:b1].astype(np.float32) * norm_scale
                self.waveform_curve.setData(x, y)

        self._waveform_slice_cache = (slice_x0, slice_x1, span, width_px)

    # --- Playback, Line Navigation, Auto-Scroll & Auto-Pause ---

    def _clamp_media_sec(self, seconds: float) -> float:
        seconds = max(0.0, float(seconds))
        total_dur = max(self._duration_sec, self._waveform_duration_sec)
        if total_dur > 0:
            seconds = min(seconds, total_dur)
        return seconds

    def _set_player_position(self, ms: int, exact: bool = True):
        if isinstance(self.player, MpvPlayerAdapter):
            self.player.setPosition(ms, exact=exact)
        else:
            self.player.setPosition(ms)

    def _seek_to(self, seconds: float, center_waveform: bool = False, exact: bool = True):
        seconds = self._clamp_media_sec(seconds)
        self._last_pos_sec = seconds
        self._anchor_pos_sec = seconds
        self._anchor_time = time.monotonic()
        self._reset_view_on_waveform = False
        self.playhead.setPos(seconds)
        self._update_time_label(seconds)
        self._update_subtitle_preview_at(seconds)
        self._set_player_position(int(round(seconds * 1000)), exact=exact)
        if center_waveform:
            self._auto_scroll_waveform(seconds, force=True)

    def _on_playhead_dragged(self, _line):
        self._dragging_playhead = True
        self._reset_view_on_waveform = False
        sec = self._clamp_media_sec(float(self.playhead.value()))
        if sec != float(self.playhead.value()):
            self.playhead.setPos(sec)
        self._last_pos_sec = sec
        self._anchor_pos_sec = sec
        self._anchor_time = time.monotonic()
        self._update_time_label(sec)
        self._update_subtitle_preview_at(sec)

        now = time.monotonic()
        if (now - self._last_scrub_seek_at) >= 0.05:
            self._last_scrub_seek_at = now
            self._set_player_position(int(round(sec * 1000)), exact=False)

    def _on_playhead_drag_finished(self, _line):
        was_dragging = self._dragging_playhead
        self._dragging_playhead = False
        sec = self._clamp_media_sec(float(self.playhead.value()))
        self._seek_to(sec, exact=True)
        if was_dragging and self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self._playhead_timer.start()

    def _on_playhead_timer_tick(self):
        if (
            self._dragging_playhead
            or self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState
        ):
            self._playhead_timer.stop()
            return

        speed = float(self.combo_speed.currentData() or 1.0)
        elapsed = max(0.0, time.monotonic() - self._anchor_time)
        est_sec = self._clamp_media_sec(self._anchor_pos_sec + min(elapsed, 0.06) * speed)
        self.playhead.setPos(est_sec)
        if self.chk_auto_scroll.isChecked():
            self._auto_scroll_waveform(est_sec)

    def prev_subtitle(self):
        if not self.subtitles:
            self._seek_to(0.0, center_waveform=True)
            return

        now = self.player.position() / 1000.0
        ordered = sorted(enumerate(self.subtitles), key=lambda item: item[1]["start"])

        for idx, sub in ordered:
            if sub["start"] + 0.6 < now <= sub["end"] + 0.15:
                self.table.selectRow(idx)
                self._seek_to(sub["start"], center_waveform=True)
                return

        prev_candidates = [(idx, sub) for idx, sub in ordered if sub["start"] < now - 0.15]
        if prev_candidates:
            idx, sub = prev_candidates[-1]
            self.table.selectRow(idx)
            self._seek_to(sub["start"], center_waveform=True)
        else:
            idx, sub = ordered[0]
            self.table.selectRow(idx)
            self._seek_to(sub["start"], center_waveform=True)

    def next_subtitle(self):
        if not self.subtitles:
            return

        now = self.player.position() / 1000.0
        ordered = sorted(enumerate(self.subtitles), key=lambda item: item[1]["start"])

        next_candidates = [(idx, sub) for idx, sub in ordered if sub["start"] > now + 0.05]
        if next_candidates:
            idx, sub = next_candidates[0]
            self.table.selectRow(idx)
            self._seek_to(sub["start"], center_waveform=True)

    def _on_user_panned(self):
        self._reset_view_on_waveform = False
        if (
            self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
            and self.chk_auto_scroll.isChecked()
        ):
            self.chk_auto_scroll.setChecked(False)

    def toggle_play(self):
        if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.player.pause()
        else:
            self.player.play()

    def _on_playback_state_changed(self, state):
        if state == QMediaPlayer.PlaybackState.PlayingState:
            self.btn_play.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_MediaPause))
            self._anchor_pos_sec = self._last_pos_sec
            self._anchor_time = time.monotonic()
            if not self._dragging_playhead:
                self._playhead_timer.start()
        else:
            self._playhead_timer.stop()
            self.btn_play.setIcon(self.style().standardIcon(QStyle.StandardPixmap.SP_MediaPlay))

    def _on_duration_changed(self, duration_ms: int):
        self._duration_sec = duration_ms / 1000.0
        self._update_time_label(self.player.position() / 1000.0)
        if self._reset_view_on_waveform and self._duration_sec > 0:
            self.plot_widget.setXRange(0, min(20.0, self._duration_sec), padding=0)

    def _update_subtitle_preview_at(self, current_sec: float):
        active_lines = []
        new_active_row = -1
        include_translation = self.act_preview_translation.isChecked()
        for idx in sorted(self._query_overlapping_indices(current_sec, current_sec)):
            sub = self.subtitles[idx]
            if sub["start"] <= current_sec <= sub["end"]:
                line = sub["text"]
                tr = sub.get("translation", "").strip()
                if include_translation and tr:
                    line = f"{line}\n{tr}" if line else tr
                active_lines.append(line)
                if new_active_row == -1:
                    new_active_row = idx

        self.sub_preview.setText(" | ".join(active_lines))

        if new_active_row != self._active_row:
            self._highlight_active_row(new_active_row)

    def _on_position_changed(self, position_ms: int):
        if self._dragging_playhead:
            return

        current_sec = position_ms / 1000.0
        is_playing = self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState

        if (
            is_playing
            and self.chk_auto_pause.isChecked()
            and current_sec > self._last_pos_sec
        ):
            crossed_ends = [
                self.subtitles[idx]["end"]
                for idx in self._query_overlapping_indices(self._last_pos_sec, current_sec)
                if self.subtitles[idx]["start"] <= self._last_pos_sec < self.subtitles[idx]["end"] <= current_sec
            ]
            if crossed_ends:
                stop_at = min(crossed_ends)
                self._last_pos_sec = stop_at
                self._anchor_pos_sec = stop_at
                self._anchor_time = time.monotonic()
                self.player.pause()
                self._set_player_position(int(round(stop_at * 1000)), exact=True)
                current_sec = stop_at

        self._last_pos_sec = current_sec
        self._anchor_pos_sec = current_sec
        self._anchor_time = time.monotonic()
        self.playhead.setPos(current_sec)
        self._update_time_label(current_sec)

        if self.chk_auto_scroll.isChecked() and is_playing:
            self._auto_scroll_waveform(current_sec)

        self._update_subtitle_preview_at(current_sec)

    def _auto_scroll_waveform(self, current_sec: float, force: bool = False):
        x_min, x_max = self.plot_widget.viewRange()[0]
        span = x_max - x_min
        if span <= 0:
            return

        total_dur = max(self._duration_sec, self._waveform_duration_sec)
        target_start = current_sec - (span * 0.5)
        max_start = max(0.0, total_dur - span)
        new_start = max(0.0, min(target_start, max_start))

        min_shift = 0.005 if force else max(
            0.005,
            (span / max(1.0, float(self.plot_widget.viewport().width()))) * 1.5
        )
        if abs(new_start - x_min) > min_shift:
            self.plot_widget.setXRange(new_start, new_start + span, padding=0)

    @staticmethod
    def _visible_character_count(text: str) -> int:
        return len(re.sub(r"\s+", " ", str(text or "")).strip())

    def _warning_cells(self, sub: dict) -> dict[int, str]:
        if not self._long_line_enabled:
            return {}
        original = self._visible_character_count(sub.get("text", ""))
        translation = self._visible_character_count(sub.get("translation", ""))
        limit = self._long_line_limit

        if self._long_line_count_mode == "subtitle":
            if original > limit:
                return {
                    2: f"Subtitle: {original} characters (limit: {limit})"
                }
            return {}

        if self._long_line_count_mode == "translation":
            if translation > limit:
                return {
                    3: f"Translation: {translation} characters (limit: {limit})"
                }
            return {}

        total = original + translation
        if total <= limit:
            return {}
        tip = f"Subtitle + Translation: {total} characters (limit: {limit})"
        cells = {2: tip}
        if translation:
            cells[3] = tip
        return cells

    def _apply_row_length_style(self, row: int):
        if not hasattr(self, "table"):
            return
        if row < 0 or row >= self.table.rowCount():
            return
        warnings = self._warning_cells(self.subtitles[row])
        colors = get_theme_colors()
        for col in range(len(self.TABLE_COLUMNS)):
            item = self.table.item(row, col)
            if item is None:
                continue
            if row == self._active_row:
                item.setBackground(colors["active_bg"])
                item.setForeground(colors["active_fg"])
            elif col in warnings:
                item.setBackground(colors["warning_bg"])
                item.setForeground(colors["warning_fg"])
            else:
                item.setBackground(DEFAULT_ROW_BG)
                item.setForeground(DEFAULT_ROW_FG)
            item.setToolTip(warnings.get(col, ""))

    def _apply_all_length_styles(self):
        if not hasattr(self, "table"):
            return
        for row in range(self.table.rowCount()):
            self._apply_row_length_style(row)

    def _count_long_lines(self) -> int:
        return sum(1 for sub in self.subtitles if self._warning_cells(sub))

    def _long_line_count_label(self) -> str:
        return {
            "subtitle": "subtitle",
            "translation": "translation",
            "both": "subtitle + translation",
        }.get(self._long_line_count_mode, "subtitle")

    def _highlight_active_row(self, new_row: int):
        self._updating_ui = True
        try:
            old_row = self._active_row
            if 0 <= old_row < self.table.rowCount():
                self._active_row = -1
                self._apply_row_length_style(old_row)

            if 0 <= new_row < self.table.rowCount():
                self._active_row = new_row
                self._apply_row_length_style(new_row)
                if (
                    self.chk_auto_scroll.isChecked()
                    and self.table.state() != QAbstractItemView.State.EditingState
                ):
                    first_visible_col = next(
                        (c for c in range(len(self.TABLE_COLUMNS))
                         if not self.table.isColumnHidden(c)),
                        0
                    )
                    self.table.scrollToItem(
                        self.table.item(new_row, first_visible_col),
                        QAbstractItemView.ScrollHint.EnsureVisible
                    )
            else:
                self._active_row = -1
        finally:
            self._updating_ui = False

    def _update_time_label(self, current_sec: float):
        self.time_label.setText(
            f"{format_display_time(current_sec)} / {format_display_time(self._duration_sec)}"
        )

    def _on_waveform_clicked(self, event):
        if event.button() != Qt.MouseButton.LeftButton:
            return

        vb = self.plot_widget.plotItem.vb
        click_scene_pos = event.scenePos()
        if not vb.sceneBoundingRect().contains(click_scene_pos):
            return

        mouse_point = vb.mapSceneToView(click_scene_pos)
        click_sec = mouse_point.x()

        if self.act_snap.isChecked() and self.subtitles:
            x_min, x_max = vb.viewRange()[0]
            span = max(1e-6, x_max - x_min)
            vb_width = max(1.0, float(vb.width()))
            tol_sec = self._snap_radius_px * (span / vb_width) + 0.05

            click_x_px = click_scene_pos.x()
            best_dist_px = self._snap_radius_px
            snap_sec: float | None = None
            snap_row: int = -1

            for idx in self._query_overlapping_indices(click_sec - tol_sec, click_sec + tol_sec):
                sub = self.subtitles[idx]
                for boundary_sec in (sub["start"], sub["end"]):
                    line_x_px = vb.mapViewToScene(QPointF(boundary_sec, 0.0)).x()
                    dist_px = abs(click_x_px - line_x_px)
                    if dist_px <= best_dist_px:
                        best_dist_px = dist_px
                        snap_sec = boundary_sec
                        snap_row = idx

            if snap_sec is not None:
                self._seek_to(snap_sec)
                if 0 <= snap_row < self.table.rowCount():
                    self.table.selectRow(snap_row)
                return

        self._seek_to(click_sec)

    def _on_boundary_line_clicked(self, idx: int, region: pg.LinearRegionItem, is_end: bool):
        if not self.act_snap.isChecked():
            return
        start, end = region.getRegion()
        target_sec = end if is_end else start
        self._seek_to(target_sec)
        if 0 <= idx < self.table.rowCount():
            self.table.selectRow(idx)

    # --- Subtitle Management & Export ---

    def load_srt(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Import SRT or JSON", "", "Subtitle Files (*.srt *.json);;SRT Files (*.srt);;JSON Files (*.json)"
        )
        if not path:
            return

        matching_media = self._find_matching_media(path)
        if matching_media:
            self._load_media_from_path(matching_media)

        with open(path, "r", encoding="utf-8-sig") as f:
            raw = f.read()

        if path.lower().endswith(".json"):
            loaded, meta = parse_json_subtitles(raw)
            self.source_locale = meta.get("source_locale", "") or detect_locale_from_filename(path)
            self.translation_locale = meta.get("translation_locale", "")
            if any(s.get("translation", "").strip() for s in loaded):
                self._column_actions[3].setChecked(True)
        else:
            loaded = parse_srt(raw)
            self.source_locale = detect_locale_from_filename(path)
            self.translation_locale = ""

        self._update_locale_menu_label()
        self._push_undo_snapshot()
        self.subtitles = loaded
        self._rebuild_table_and_regions()
        self._update_find_counter()

    def load_translation_srt(self):
        if not self.subtitles:
            QMessageBox.critical(
                self,
                "Import Translation Error",
                "Import or create the original subtitles before importing a translation SRT."
            )
            return

        path, _ = QFileDialog.getOpenFileName(
            self, "Import Translation SRT", "", "SRT Files (*.srt)"
        )
        if not path:
            return

        with open(path, "r", encoding="utf-8-sig") as f:
            translated_subs, last_index = parse_srt_with_indices(f.read())

        expected_len = len(self.subtitles)
        actual_len = len(translated_subs)

        if actual_len != expected_len or (last_index is not None and last_index != expected_len):
            QMessageBox.critical(
                self,
                "Index Length Mismatch",
                f"Translation SRT length/index does not match the current subtitles.\n\n"
                f"Expected count: {expected_len}\n"
                f"Imported count: {actual_len}"
                + (f" (last index: {last_index})" if last_index is not None else "")
            )
            return

        detected_locale = detect_locale_from_filename(path)
        if detected_locale:
            self.translation_locale = detected_locale
            self._update_locale_menu_label()

        self._push_undo_snapshot()
        self._updating_ui = True
        for row, tr_sub in enumerate(translated_subs):
            tr_text = tr_sub["text"]
            self.subtitles[row]["translation"] = tr_text
            self.table.item(row, 3).setText(tr_text)
        self._updating_ui = False

        if not self._column_actions[3].isChecked():
            self._column_actions[3].setChecked(True)
        elif self.act_word_wrap.isChecked():
            self.table.resizeRowsToContents()
        self._apply_all_length_styles()

        self._update_find_counter()
        self._on_position_changed(self.player.position())

    def translate_subtitles(self):
        if not self.subtitles:
            QMessageBox.information(
                self, "Translate Subtitles",
                "Load or create subtitle lines first."
            )
            return
        if self._translation_worker is not None and self._translation_worker.isRunning():
            QMessageBox.information(
                self, "Translation Running", "A translation is already in progress."
            )
            return

        selected_rows = sorted({
            index.row() for index in self.table.selectionModel().selectedRows()
        })
        dlg = TranslateSubtitlesDialog(
            self.subtitles,
            selected_rows,
            self.source_locale or "",
            self.translation_locale or "",
            self
        )
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return

        items, source, target, config = dlg.get_request()
        if not items:
            return

        progress = QProgressDialog(
            "Translating subtitles...", "Cancel", 0, len(items), self
        )
        progress.setWindowTitle("Translate Subtitles")
        progress.setWindowModality(Qt.WindowModality.WindowModal)
        progress.setMinimumDuration(0)
        progress.setAutoClose(False)
        progress.setAutoReset(False)
        progress.setValue(0)

        worker = TranslationWorker(items, source, target, config, parent=self)
        self._translation_worker = worker

        def close_progress():
            progress.close()
            self._translation_worker = None

        def on_progress(done: int, total: int, message: str):
            progress.setMaximum(total)
            progress.setValue(done)
            progress.setLabelText(message)

        def on_finished(results: dict, failures: list):
            close_progress()
            self._apply_translation_results(results, target, source, failures)

        def on_failed(message: str):
            close_progress()
            QMessageBox.warning(self, "Translation Failed", message)

        def on_cancelled():
            close_progress()

        progress.canceled.connect(worker.cancel)
        worker.progress.connect(on_progress)
        worker.finished_ok.connect(on_finished)
        worker.failed.connect(on_failed)
        worker.cancelled.connect(on_cancelled)
        worker.start()

    def _apply_translation_results(
        self,
        results: dict,
        target: str,
        source: str,
        failures: list
    ):
        applied = {
            int(idx): str(text)
            for idx, text in results.items()
            if 0 <= int(idx) < len(self.subtitles)
        }

        if applied:
            self._push_undo_snapshot()
            self._updating_ui = True
            try:
                for idx, text in applied.items():
                    self.subtitles[idx]["translation"] = text
                    item = self.table.item(idx, 3)
                    if item is not None:
                        item.setText(text)
            finally:
                self._updating_ui = False

            self._apply_all_length_styles()

            if source and source != "auto" and not self.source_locale:
                self.source_locale = source
            self.translation_locale = target
            self._update_locale_menu_label()

            if not self._column_actions[3].isChecked():
                self._column_actions[3].setChecked(True)
            elif self.act_word_wrap.isChecked():
                self.table.resizeRowsToContents()

            self._update_find_counter()
            self._on_position_changed(self.player.position())

        if failures:
            details = []
            for idx, message in failures[:8]:
                first_line = str(message).strip().splitlines()[0] if str(message).strip() else "Unknown error"
                details.append(f"Line {idx + 1}: {first_line[:300]}")
            if len(failures) > 8:
                details.append(f"...and {len(failures) - 8} more failure(s).")
            QMessageBox.warning(
                self,
                "Translation Partially Failed",
                f"Translated {len(applied)} line(s).\n\n" + "\n".join(details)
            )
        elif applied:
            QMessageBox.information(
                self,
                "Translation Complete",
                f"Translated {len(applied)} line(s) to {target}."
            )
        else:
            QMessageBox.warning(
                self, "Translation Failed", "No lines were translated."
            )

    def generate_subtitles_with_whisper(self):
        if self._whisper_worker is not None and self._whisper_worker.isRunning():
            QMessageBox.information(
                self, "Whisper Running", "A transcription is already in progress."
            )
            return

        media_path = self.media_path
        if not media_path or not os.path.isfile(media_path):
            file_filter = (
                "Media Files (*.mp4 *.mkv *.mov *.avi *.webm *.mp3 *.wav *.flac *.ogg *.m4a *.aac *.opus);;"
                "Video Files (*.mp4 *.mkv *.mov *.avi *.webm);;"
                "Audio Files (*.mp3 *.wav *.flac *.ogg *.m4a *.aac *.opus)"
            )
            media_path, _ = QFileDialog.getOpenFileName(
                self, "Select Media for Transcription", "", file_filter
            )
            if not media_path:
                return
            self._load_media_from_path(media_path)

        if not shutil.which("ffmpeg"):
            QMessageBox.warning(
                self,
                "FFmpeg Missing",
                "FFmpeg is required to extract audio for Whisper and was not found in PATH."
            )
            return

        dlg = WhisperGenerateDialog(source_locale=self.source_locale or "", parent=self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        config = dlg.get_config()

        progress = QProgressDialog("Preparing transcription...", "Cancel", 0, 100, self)
        progress.setWindowTitle("Generate Subtitles (Whisper)")
        progress.setWindowModality(Qt.WindowModality.WindowModal)
        progress.setMinimumDuration(0)
        progress.setAutoClose(False)
        progress.setAutoReset(False)
        progress.setValue(0)

        worker = WhisperWorker(
            media_path=media_path,
            binary=config["binary"],
            model=config["model"],
            locale=config["locale"],
            threads=config["threads"],
            use_gpu=config["use_gpu"],
            translate=config["translate"],
            max_len=config["max_len"],
            split_on_word=config["split_on_word"],
            vad_model=config["vad_model"],
            parent=self,
        )
        self._whisper_worker = worker

        def close_progress():
            progress.close()
            self._whisper_worker = None

        def on_progress(percent: int, stage: str):
            progress.setValue(max(0, min(100, percent)))
            progress.setLabelText(stage)

        def on_finished(subtitles: list, detected_locale: str):
            close_progress()
            self._apply_generated_subtitles(subtitles, config, detected_locale, "Whisper")

        def on_failed(message: str):
            close_progress()
            QMessageBox.warning(self, "Transcription Failed", message)

        def on_cancelled():
            close_progress()

        progress.canceled.connect(worker.cancel)
        worker.progress.connect(on_progress)
        worker.finished_ok.connect(on_finished)
        worker.failed.connect(on_failed)
        worker.cancelled.connect(on_cancelled)
        worker.start()

    def _apply_generated_subtitles(
        self,
        generated: list[dict],
        config: dict,
        detected_locale: str,
        source_label: str = "Transcription"
    ):
        if not generated:
            QMessageBox.warning(
                self,
                "No Subtitles Generated",
                f"{source_label} did not produce any subtitle lines."
            )
            return

        mode = "replace"
        if self.subtitles:
            box = QMessageBox(self)
            box.setWindowTitle("Apply Generated Subtitles")
            box.setIcon(QMessageBox.Icon.Question)
            box.setText(f"{source_label} generated {len(generated)} subtitle line(s).")
            box.setInformativeText(
                "Replace the current subtitles or append the generated lines?"
            )
            replace_btn = box.addButton("Replace", QMessageBox.ButtonRole.AcceptRole)
            append_btn = box.addButton("Append", QMessageBox.ButtonRole.ActionRole)
            cancel_btn = box.addButton(QMessageBox.StandardButton.Cancel)
            box.setDefaultButton(replace_btn)
            box.exec()
            clicked = box.clickedButton()
            if clicked is None or clicked is cancel_btn:
                return
            if clicked is append_btn:
                mode = "append"

        if mode == "replace":
            new_subtitles = generated
        else:
            new_subtitles = sorted(
                copy.deepcopy(self.subtitles) + generated,
                key=lambda sub: sub["start"]
            )

        self._push_undo_snapshot()
        self.subtitles = new_subtitles
        if mode == "replace":
            self.translation_locale = ""

        chosen_locale = str(config.get("locale") or "").strip()
        if chosen_locale != "auto" and is_proper_locale(chosen_locale):
            self.source_locale = normalize_locale_tag(chosen_locale)

        self._update_locale_menu_label()
        self._rebuild_table_and_regions()
        self._update_find_counter()

        notes: list[str] = []
        if detected_locale:
            notes.append(
                f"Detected language: {locale_display_name(detected_locale)} "
                f"({detected_locale})."
            )
        if not self.source_locale:
            notes.append(
                "Source locale is not set. Choose a region- or script-specific "
                "locale via File > Set Locales."
            )

        action = "Replaced the subtitles with" if mode == "replace" else "Appended"
        message = f"{action} {len(generated)} generated line(s)."
        if notes:
            message += "\n\n" + "\n".join(notes)
        QMessageBox.information(self, "Transcription Complete", message)

    def save_srt(self):
        has_translation = any(s.get("translation", "").strip() for s in self.subtitles)
        field = "text"

        if has_translation or not self.table.isColumnHidden(3):
            orig_label = f"Original ({self.source_locale})" if self.source_locale else "Original (Subtitle Text)"
            tr_label = f"Translation ({self.translation_locale})" if self.translation_locale else "Translation"
            choices = [orig_label, tr_label]
            default_idx = 1 if (has_translation and not self.table.isColumnHidden(3)) else 0
            choice, ok = QInputDialog.getItem(
                self,
                "Export SRT",
                "Select column to export:",
                choices,
                default_idx,
                False
            )
            if not ok:
                return
            field = "translation" if choice == tr_label else "text"

        locale_suffix = (
            f".{self.translation_locale}" if (field == "translation" and self.translation_locale)
            else f".{self.source_locale}" if (field == "text" and self.source_locale)
            else ""
        )
        base_stem = "translation" if field == "translation" else "subtitles"
        default_name = f"{base_stem}{locale_suffix}.srt"

        path, _ = QFileDialog.getSaveFileName(self, "Export SRT", default_name, "SRT Files (*.srt)")
        if not path:
            return

        sorted_subs = sorted(self.subtitles, key=lambda s: s["start"])
        with open(path, "w", encoding="utf-8") as f:
            f.write(dump_srt(sorted_subs, field=field))

    def save_json(self):
        has_translation = any(s.get("translation", "").strip() for s in self.subtitles)
        needs_source = not self.source_locale.strip()
        needs_translation = has_translation and not self.translation_locale.strip()

        if needs_source or needs_translation:
            if not self.configure_locales():
                return

        path, _ = QFileDialog.getSaveFileName(self, "Export JSON", "subtitles.json", "JSON Files (*.json)")
        if not path:
            return

        sorted_subs = sorted(self.subtitles, key=lambda s: s["start"])
        with open(path, "w", encoding="utf-8") as f:
            f.write(
                dump_json(
                    sorted_subs,
                    source_locale=self.source_locale,
                    translation_locale=self.translation_locale
                )
            )

    def _tiny_media_gaps(
        self,
        sequence: list[dict],
        padding_ms: int,
        exclude_intro_outro: bool,
        prevent_overlap: bool = True
    ) -> tuple[list[dict], float]:
        min_gap_sec = MIN_MEDIA_GAP_SEC
        subs = sorted(self.subtitles, key=lambda s: s["start"])
        needs_orig = sequence_has_type(sequence, SEQUENCE_ORIGINAL)
        needs_trans = sequence_has_type(sequence, SEQUENCE_TRANSLATION)
        items = build_media_export_items(
            subs,
            self._duration_sec,
            padding_ms / 1000.0,
            needs_orig,
            needs_trans,
            prevent_overlap=prevent_overlap
        )
        if not items:
            return [], min_gap_sec

        gap_before, gap_after_last = compute_media_gaps(
            items,
            self._duration_sec,
            True,
            exclude_intro_outro,
            0.001
        )
        tiny: list[dict] = []
        for index, (start, end) in sorted(gap_before.items()):
            duration = end - start
            if duration <= min_gap_sec:
                after_line = (
                    items[index - 1]["source_index"] if index > 0 else None
                )
                tiny.append({
                    "kind": "intro" if index == 0 else "between",
                    "after_line": after_line,
                    "start": start,
                    "end": end,
                    "duration": duration,
                })
        if gap_after_last is not None:
            start, end = gap_after_last
            duration = end - start
            if duration <= min_gap_sec:
                tiny.append({
                    "kind": "outro",
                    "after_line": None,
                    "start": start,
                    "end": end,
                    "duration": duration,
                })
        return tiny, min_gap_sec

    def export_media_clips(self):
        if not self.subtitles:
            QMessageBox.information(
                self,
                "No Subtitles",
                "Import or create at least one subtitle line before exporting media clips."
            )
            return

        if self._long_line_enabled:
            flagged = [
                (idx, sub) for idx, sub in enumerate(self.subtitles)
                if self._warning_cells(sub)
            ]
            if flagged:
                details = []
                for idx, sub in flagged[:5]:
                    original = self._visible_character_count(sub.get("text", ""))
                    translation = self._visible_character_count(
                        sub.get("translation", "")
                    )
                    details.append(
                        f"Line {idx + 1}: original {original}, "
                        f"translation {translation} characters"
                    )
                if len(flagged) > 5:
                    details.append(f"...and {len(flagged) - 5} more.")

                box = QMessageBox(self)
                box.setWindowTitle("Long Subtitle Lines")
                box.setIcon(QMessageBox.Icon.Warning)
                box.setText(
                    f"{len(flagged)} subtitle line(s) exceed the character limit "
                    f"({self._long_line_limit}, {self._long_line_count_label()})."
                )
                box.setInformativeText(
                    "\n".join(details) + "\n\nExport media anyway?"
                )
                export_btn = box.addButton(
                    "Export Anyway", QMessageBox.ButtonRole.AcceptRole
                )
                cancel_btn = box.addButton(QMessageBox.StandardButton.Cancel)
                box.setDefaultButton(cancel_btn)
                box.exec()
                if box.clickedButton() is not export_btn:
                    return

        has_translations = any(s.get("translation", "").strip() for s in self.subtitles)
        media_is_video = bool(
            self.media_path
            and os.path.splitext(self.media_path)[1].lower() in VIDEO_EXTENSIONS
        )
        selected_line_index = self._active_row
        if not (0 <= selected_line_index < len(self.subtitles)):
            row = self.table.currentRow()
            selected_line_index = (
                row if 0 <= row < len(self.subtitles) else -1
            )
        dlg = ExportMediaClipsDialog(
            line_count=len(self.subtitles),
            has_translations=has_translations,
            translation_locale=self.translation_locale,
            media_is_video=media_is_video,
            tiny_gap_provider=self._tiny_media_gaps,
            subtitles=self.subtitles,
            media_path=self.media_path or "",
            duration_sec=self._duration_sec,
            selected_line_index=selected_line_index,
            parent=self
        )
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return

        options = dlg.get_options()
        needs_orig = sequence_has_type(options["sequence"], SEQUENCE_ORIGINAL)
        needs_trans = sequence_has_type(options["sequence"], SEQUENCE_TRANSLATION)

        if needs_orig and (not self.media_path or not os.path.isfile(self.media_path)):
            QMessageBox.warning(
                self,
                "No Media Loaded",
                "Open a video or audio file first before exporting sequences containing original audio."
            )
            return

        if needs_trans and not has_translations:
            QMessageBox.warning(
                self,
                "No Translations Found",
                "The selected sequence includes Translation TTS, but all Translation cells are empty."
            )
            return

        if needs_trans:
            tts_config = options.get("tts_config") or tts_settings_snapshot()
            backend = tts_config.get("backend", TTS_BACKEND_SYSTEM)
            if backend == TTS_BACKEND_SYSTEM and not system_tts_available():
                QMessageBox.warning(
                    self,
                    "System TTS Unavailable",
                    "No system TTS engine is available. Select Piper or install espeak-ng."
                )
                return

            voices = OfflineTTSEngine.list_voices(tts_config)
            voice_names = {voice_id for voice_id, _label in voices}
            selected_voice = str(options.get("tts_voice") or "")
            target_locale = str(options.get("tts_locale") or "")

            if selected_voice in ("", "__mapped__"):
                if not target_locale:
                    QMessageBox.warning(
                        self,
                        "Target Locale Missing",
                        "Set the translation locale before exporting TTS audio."
                    )
                    return
                if not is_proper_locale(target_locale):
                    QMessageBox.warning(
                        self,
                        "Invalid Target Locale",
                        "The target locale must include a region or script "
                        "(for example en-US or tr-TR)."
                    )
                    return
                mapping = tts_config.get(f"{backend}_locale_map", {})
                resolved = resolve_mapped_voice(
                    target_locale, mapping, voice_names
                )
                if not resolved:
                    QMessageBox.warning(
                        self,
                        "No Voice Mapped",
                        f"No voice is mapped for locale '{target_locale}'.\n\n"
                        "Add a mapping in Settings > TTS, or select an explicit voice "
                        "in the export dialog."
                    )
                    return
                options["tts_voice"] = resolved
            elif selected_voice not in voice_names:
                QMessageBox.warning(
                    self,
                    "Voice Not Found",
                    f"The selected voice is not installed: {selected_voice}\n\n"
                    "Refresh voices in Settings > TTS."
                )
                return

        ext = options["ext"]
        is_video = ext in VIDEO_EXPORT_FORMATS
        if options["mode"] == "concat":
            base_stem = (
                os.path.splitext(os.path.basename(self.media_path))[0]
                if self.media_path else "subtitles"
            )
            default_name = f"{base_stem}_media.{ext}"
            file_label = "Video File" if is_video else "Audio File"
            target_path, _ = QFileDialog.getSaveFileName(
                self, "Save Concatenated Media", default_name, f"{file_label} (*.{ext})"
            )
        else:
            target_path = QFileDialog.getExistingDirectory(
                self, "Select Output Folder for Media Clips"
            )

        if not target_path:
            return

        sorted_subs = sorted(copy.deepcopy(self.subtitles), key=lambda s: s["start"])

        progress = ExportProgressDialog(self)

        self._export_worker = MediaExportWorker(
            media_path=self.media_path,
            subtitles=sorted_subs,
            duration_sec=self._duration_sec,
            options=options,
            target_path=target_path,
            parent=self
        )

        def on_progress(cur: int, total: int, msg: str):
            progress.set_stage_progress(cur, total, msg)

        def on_final_progress(percent: int, msg: str):
            progress.set_final_progress(percent, msg)

        def on_finished(summary: str):
            progress.close()
            self._export_worker = None
            QMessageBox.information(self, "Export Complete", summary)

        def on_failed(err: str):
            progress.close()
            self._export_worker = None
            QMessageBox.warning(self, "Export Failed", err)

        def on_cancelled():
            progress.close()
            self._export_worker = None

        progress.cancelled.connect(self._export_worker.cancel)
        self._export_worker.progress_updated.connect(on_progress)
        self._export_worker.final_progress_updated.connect(
            on_final_progress
        )
        self._export_worker.export_finished.connect(on_finished)
        self._export_worker.export_failed.connect(on_failed)
        self._export_worker.export_cancelled.connect(on_cancelled)

        progress.show()
        self._export_worker.start()

    def add_subtitle(self):
        self._push_undo_snapshot()
        now = round(self.player.position() / 1000.0, 2)
        new_sub = {
            "start": now,
            "end": round(now + 2.5, 2),
            "text": "New subtitle",
            "translation": ""
        }

        insert_idx = next(
            (i for i, s in enumerate(self.subtitles) if s["start"] > now),
            len(self.subtitles)
        )
        self.subtitles.insert(insert_idx, new_sub)

        self._rebuild_table_and_regions()
        self.table.selectRow(insert_idx)
        first_visible_col = next(
            (c for c in range(len(self.TABLE_COLUMNS)) if not self.table.isColumnHidden(c)),
            0
        )
        self.table.scrollToItem(
            self.table.item(insert_idx, first_visible_col),
            QAbstractItemView.ScrollHint.EnsureVisible
        )
        self._update_find_counter()

    def delete_subtitle(self):
        row = self.table.currentRow()
        if 0 <= row < len(self.subtitles):
            self._push_undo_snapshot()
            self.subtitles.pop(row)
            self._rebuild_table_and_regions()
            self._update_find_counter()

    def _rebuild_subtitle_index(self):
        intervals = [
            (float(sub["start"]), float(sub["end"]), idx)
            for idx, sub in enumerate(self.subtitles)
        ]
        intervals.sort(key=lambda item: item[0])
        self._sorted_intervals = intervals
        self._sorted_starts = [item[0] for item in intervals]
        self._max_sub_duration = max(
            (max(0.0, item[1] - item[0]) for item in intervals),
            default=0.0
        )

    def _query_overlapping_indices(self, a: float, b: float) -> list[int]:
        if not self._sorted_intervals:
            return []
        lo = bisect.bisect_left(self._sorted_starts, a - self._max_sub_duration)
        hi = bisect.bisect_right(self._sorted_starts, b)
        result = [
            idx
            for s, e, idx in self._sorted_intervals[lo:hi]
            if e >= a and s <= b
        ]
        if self._dragging_region_idx is not None and 0 <= self._dragging_region_idx < len(self.subtitles):
            d_idx = self._dragging_region_idx
            sub = self.subtitles[d_idx]
            if sub["end"] >= a and sub["start"] <= b and d_idx not in result:
                result.append(d_idx)
        return result

    def _create_region_item(self, idx: int) -> pg.LinearRegionItem:
        sub = self.subtitles[idx]
        line_pen = pg.mkPen("#2196f3", width=2)
        hover_pen = pg.mkPen("#82b1ff", width=4)
        region = pg.LinearRegionItem(
            values=(sub["start"], sub["end"]),
            brush=pg.mkBrush(33, 150, 243, 55),
            pen=line_pen,
            hoverPen=hover_pen,
            movable=False
        )
        region.setZValue(1)

        for i, line in enumerate(region.lines):
            line.setMovable(True)
            line.setHoverPen(hover_pen)
            line.setAcceptedMouseButtons(Qt.MouseButton.LeftButton)
            line.sigClicked.connect(
                lambda _line, _ev, r=region, row_idx=idx, end_flag=(i == 1):
                    self._on_boundary_line_clicked(row_idx, r, is_end=end_flag)
            )

        region.sigRegionChanged.connect(lambda r=region, row_idx=idx: self._on_region_dragged(row_idx, r))
        region.sigRegionChangeFinished.connect(
            lambda r=region, row_idx=idx: self._on_region_drag_finished(row_idx, r)
        )
        return region

    def _sync_visible_regions(self):
        if not self.subtitles:
            for region in self._active_regions.values():
                self.plot_widget.removeItem(region)
            self._active_regions.clear()
            self.subtitle_overview.setVisible(False)
            return

        x_min, x_max = self.plot_widget.viewRange()[0]
        span = max(1e-6, x_max - x_min)
        visible_indices = self._query_overlapping_indices(x_min, x_max)

        if len(visible_indices) > self.MAX_INTERACTIVE_REGIONS:
            keep = {self._dragging_region_idx} if self._dragging_region_idx is not None else set()
            for idx in list(self._active_regions.keys()):
                if idx not in keep:
                    reg = self._active_regions.pop(idx)
                    self.plot_widget.removeItem(reg)
            self.subtitle_overview.setVisible(True)
            return

        self.subtitle_overview.setVisible(False)
        margin = span * 0.5
        buffered = self._query_overlapping_indices(x_min - margin, x_max + margin)
        if len(buffered) > self.MAX_INTERACTIVE_REGIONS * 2:
            target_set = set(visible_indices)
        else:
            target_set = set(buffered)

        if self._dragging_region_idx is not None and 0 <= self._dragging_region_idx < len(self.subtitles):
            target_set.add(self._dragging_region_idx)

        for idx in list(self._active_regions.keys()):
            if idx not in target_set:
                reg = self._active_regions.pop(idx)
                self.plot_widget.removeItem(reg)

        prev_updating = self._updating_ui
        self._updating_ui = True
        try:
            for idx in target_set:
                if idx not in self._active_regions:
                    reg = self._create_region_item(idx)
                    self.plot_widget.addItem(reg)
                    self._active_regions[idx] = reg
        finally:
            self._updating_ui = prev_updating

    def _rebuild_table_and_regions(self):
        self._updating_ui = True
        self._active_row = -1
        self._dragging_region_idx = None

        for region in self._active_regions.values():
            self.plot_widget.removeItem(region)
        self._active_regions.clear()

        self.table.setUpdatesEnabled(False)
        self.table.blockSignals(True)
        header = self.table.horizontalHeader()
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.Fixed)
        try:
            self.table.setRowCount(0)
            self.table.setRowCount(len(self.subtitles))
            for row, sub in enumerate(self.subtitles):
                self.table.setItem(row, 0, QTableWidgetItem(f"{sub['start']:.2f}"))
                self.table.setItem(row, 1, QTableWidgetItem(f"{sub['end']:.2f}"))
                self.table.setItem(row, 2, QTableWidgetItem(sub["text"]))
                self.table.setItem(row, 3, QTableWidgetItem(sub.get("translation", "")))
            self._apply_all_length_styles()
        finally:
            header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
            header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
            if self.act_word_wrap.isChecked():
                self.table.resizeRowsToContents()
            self.table.blockSignals(False)
            self.table.setUpdatesEnabled(True)

        self._rebuild_subtitle_index()
        self.subtitle_overview.set_subtitles(self.subtitles)
        self._sync_visible_regions()

        self._updating_ui = False
        self._on_position_changed(self.player.position())

    def _on_region_dragged(self, idx: int, region: pg.LinearRegionItem):
        if self._updating_ui or idx >= len(self.subtitles):
            return
        if self._drag_start_snapshot is None:
            self._drag_start_snapshot = copy.deepcopy(self.subtitles)
        self._dragging_region_idx = idx

        self._updating_ui = True
        start, end = region.getRegion()
        start, end = max(0.0, start), max(0.0, end)
        self.subtitles[idx]["start"] = start
        self.subtitles[idx]["end"] = end
        self._max_sub_duration = max(self._max_sub_duration, max(0.0, end - start))

        self.table.item(idx, 0).setText(f"{start:.2f}")
        self.table.item(idx, 1).setText(f"{end:.2f}")
        self._updating_ui = False

    def _on_region_drag_finished(self, idx: int, region: pg.LinearRegionItem):
        self._dragging_region_idx = None
        if self._drag_start_snapshot is not None:
            self._push_undo_snapshot(self._drag_start_snapshot)
            self._drag_start_snapshot = None
        self._rebuild_subtitle_index()
        self.subtitle_overview.set_subtitles(self.subtitles)
        self._sync_visible_regions()

    def _on_table_cell_changed(self, row: int, col: int):
        if self._updating_ui or row >= len(self.subtitles):
            return
        self._updating_ui = True
        prev_snapshot = copy.deepcopy(self.subtitles)
        changed = False
        timing_changed = False
        try:
            if col == 0:
                val = max(0.0, float(self.table.item(row, 0).text()))
                if val != self.subtitles[row]["start"]:
                    self.subtitles[row]["start"] = val
                    changed = True
                    timing_changed = True
            elif col == 1:
                val = max(0.0, float(self.table.item(row, 1).text()))
                if val != self.subtitles[row]["end"]:
                    self.subtitles[row]["end"] = val
                    changed = True
                    timing_changed = True
            elif col == 2:
                val = self.table.item(row, 2).text()
                if val != self.subtitles[row]["text"]:
                    self.subtitles[row]["text"] = val
                    changed = True
            elif col == 3:
                val = self.table.item(row, 3).text()
                if val != self.subtitles[row].get("translation", ""):
                    self.subtitles[row]["translation"] = val
                    changed = True

            if changed:
                self._push_undo_snapshot(prev_snapshot)
                if timing_changed:
                    self._rebuild_subtitle_index()
                    self.subtitle_overview.set_subtitles(self.subtitles)
                    if row in self._active_regions:
                        self._active_regions[row].setRegion(
                            (self.subtitles[row]["start"], self.subtitles[row]["end"])
                        )
                    self._sync_visible_regions()
                if self.act_word_wrap.isChecked():
                    self.table.resizeRowToContents(row)
                self._apply_row_length_style(row)
                self._update_find_counter()
                self._on_position_changed(self.player.position())
        except ValueError:
            self.table.item(row, 0).setText(f"{self.subtitles[row]['start']:.2f}")
            self.table.item(row, 1).setText(f"{self.subtitles[row]['end']:.2f}")
        finally:
            self._updating_ui = False

    def _on_table_row_clicked(self, row: int, _col: int):
        if 0 <= row < len(self.subtitles):
            self._seek_to(self.subtitles[row]["start"])
            self._update_find_counter()


if __name__ == "__main__":
    configure_qt_plugin_paths()
    app = QApplication(sys.argv)
    try:
        locale.setlocale(locale.LC_NUMERIC, "C")
    except Exception:
        pass
    apply_appearance(
        app, load_appearance_preference(), refresh_detection=True
    )
    window = SubtitleEditor()
    window.show()
    sys.exit(app.exec())