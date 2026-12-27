"""Compatibility import for Python proof callers of the native release drivers."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def _report(driver, inputs, options=(), kamotsu=None):
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp) / "report.json"
        tools = ["--kamotsu", kamotsu] if kamotsu is not None else []
        subprocess.run([HERE / driver, *inputs, output, *options, *tools], check=True,
                       stdout=subprocess.DEVNULL, env=dict(os.environ, PYTHON=sys.executable))
        return json.loads(output.read_bytes())


def machine_contracts(binary, corefile, stage, replay=None, *, kamotsu=None):
    options = ["--image", binary, "--core", corefile]
    if replay is not None:
        options.extend(["--replay-frame", replay])
    return _report("encoder_contracts.sh", [stage], options, kamotsu)


if __name__ == "__main__":
    os.environ["PYTHON"] = sys.executable
    os.execv(HERE / "encoder_contracts.sh", sys.argv)
