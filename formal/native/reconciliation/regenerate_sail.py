"""Compatibility for audit readers that still import the generation driver.

The standalone build and both input readers run in Makoto. Keep the Python
digest and JSON helpers used by independent packet checks.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import sail_preflight as pin
else:
    import sail_preflight as pin


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def stage_library(archive, folder):
    """Keep the release dictionary interface for callers still in Python."""
    if archive.is_symlink():
        raise OSError("linked Sail archive")
    stage = Path(__file__).resolve().parent/"sail_library/stage.sh"
    run = subprocess.run(["sh", stage, archive, folder], stdout=subprocess.PIPE)
    pin.check(run.returncode == 0, "different bytes for "+archive.name+" or staging failure")
    return json.loads(run.stdout)


def _source_reader(reason, *args):
    tool = Path(__file__).resolve().parent/"arm_sources/run.sh"
    run = subprocess.run(["sh", tool, *args], stdout=subprocess.PIPE)
    pin.check(run.returncode == 0, reason)
    return run.stdout


def stage_arm(src, root):
    src = src.parent if src.name == "src" else src
    info = json.loads(_source_reader("invalid Arm source or destination",
                                     "stage", "new", src, root))
    for key in ("inputs", "include_sites"):
        info[key] = list(map(tuple, info[key]))
    return info


def write(path, obj):
    with path.open("x", encoding="utf-8") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")


def recipe(arm, *, no_constant_fold=False):
    mode = "no-fold" if no_constant_fold else "fixed"
    return _source_reader("unsupported Arm recipe", "recipe", mode,
                          arm["commands"][1]).decode().split()


if __name__ == "__main__":
    import sys
    os.execvp("sh", ["sh", str(Path(__file__).with_suffix(".sh")), *sys.argv[1:]])
