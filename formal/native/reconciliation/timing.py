"""Adapter for reconciliation proof callers that supply an in-memory manifest."""

from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


@lru_cache(maxsize=1)
def _checker():
    # The mutation suite checks dozens of fresh manifests in one process.
    package = TemporaryDirectory(prefix="timing-replay-")
    root = Path(package.name)
    source = Path(__file__).resolve().parent / "replay"
    shutil.copytree(source / "src", root / "src")
    shutil.copyfile(source / "Kamotsu.toml", root / "Kamotsu.toml")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", root, "build"],
                   stdout=sys.stderr, check=True)
    return package, root / "target/debug/timing_replay"


def check(path: Path, manifest: dict) -> dict:
    files = [path / name for name in ("trials.csv", "measurement.log")]
    for file in files:
        if not file.is_file() or file.is_symlink():
            raise ValueError(f"missing or indirect {file.name}")
    _, binary = _checker()
    with TemporaryDirectory() as tmp:
        index = Path(tmp) / "manifest.json"
        index.write_text(json.dumps(manifest, allow_nan=False))
        result = subprocess.run([binary, index, *files], capture_output=True, text=True)
    if result.returncode:
        raise ValueError(result.stderr.strip() or "native timing replay failed")
    report = json.loads(result.stdout)
    report["totals"] = tuple(report["totals"])
    return report


if __name__ == "__main__":
    launcher = Path(__file__).resolve().with_suffix(".sh")
    os.execv(launcher, [launcher, *sys.argv[1:]])
