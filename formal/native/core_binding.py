"""Marshal in-memory proof observations for the Makoto Core checker."""

import atexit
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from threading import Lock


_build = Lock()


@lru_cache(maxsize=None)
def _checker(package):
    # Proof workers may need hundreds of bindings. Build once per process,
    # from local checker sources only, outside both checkout and evidence.
    root = Path(__file__).resolve().parent
    source = (root / package).resolve()
    if root not in source.parents:
        raise ValueError("expected a checker under formal/native")
    work = tempfile.TemporaryDirectory(prefix=source.name + "-")
    atexit.register(work.cleanup)
    stage = Path(work.name)
    shutil.copy2(source / "Kamotsu.toml", stage)
    shutil.copytree(source / "src", stage / "src")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", stage, "build"],
                   check=True, stdout=subprocess.DEVNULL)
    return stage / "target/debug" / source.name


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def run_checker(package, args, inputs, *, trailing=()):
    with _build:
        checker = _checker(package)
    with tempfile.TemporaryDirectory(prefix="core-inputs-") as temp:
        paths = []
        for i, data in enumerate(inputs):
            path = Path(temp) / str(i)
            path.write_bytes(data)
            paths.append(path)
        result = subprocess.run([checker, *args, *paths, *trailing], capture_output=True)
        if result.returncode or not result.stdout:
            raise ValueError(result.stderr.decode().strip() or "invalid Core inputs")
        return result.stdout


def core_check(mode, *values):
    return run_checker("core_tables", [mode], (v if mode == "source" else encoded(v) for v in values))


def compare_core(reference, candidate):
    return json.loads(core_check("compare", reference, candidate))


def qualified_calls(core, value, *, source_locations=True):
    return json.loads(core_check("qualify" if source_locations else "qualify-no-spans", core, value))


def binding_digest(core, fragment, *, source_locations=True):
    return core_check("digest" if source_locations else "digest-no-spans", core, fragment).decode()
