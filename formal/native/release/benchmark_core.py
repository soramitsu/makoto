"""Compatibility import for Python proof callers of the native Core binder."""

import os
from pathlib import Path
import sys

if __name__ == "__main__":
    os.environ["PYTHON"] = sys.executable
    os.execv(Path(__file__).with_suffix(".sh").resolve(), sys.argv)

from .encoder_contracts import _report


def bind_encoder(binary, library_core, benchmark_core, *, kamotsu=None):
    return _report("benchmark_core.sh", [binary, library_core, benchmark_core, "--no-log"],
                   kamotsu=kamotsu)


def check(binary, library_core, benchmark_core, build_log):
    return _report("benchmark_core.sh", [binary, library_core, benchmark_core, build_log])
