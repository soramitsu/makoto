"""Process adapter for the readers pinned by the ARM security manifest."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
HEADER = HERE / "regenerated_run.h"
TEMPLATE = HERE / "recorder_checks/RecorderReadback.lean.in"
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)


def invoke(mode, *data, paths=()):
    return run_checker("reconciliation/recorder_checks", [mode], data, trailing=paths)


def recorder(header):
    return json.loads(invoke("record", header))


def extract(old, current):
    return json.loads(invoke("extract", HEADER.read_bytes(), old, current))


def witness(data):
    return invoke("witness", HEADER.read_bytes(), encoded(data), paths=[TEMPLATE]).decode()
