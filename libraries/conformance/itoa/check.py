"""Check that corrupting a decimal writer or its short-buffer test reopens the expected goals."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import require

# Keep the type and control flow well formed. A parse error or a different
# obligation inventory cannot substitute for refusing the changed arithmetic.
CONTROLS = [
    ("divide", "48 + (last % 10)", "47 + (last % 10)", ["s26.postcondition.2"]),
    ("unsigned", "out[end] = qr.digit;", "out[at] = qr.digit;", ["s40.precondition.3", "s40.precondition.4"]),
    ("format_magnitude", "out[at] = 45;", "out[at] = 46;", ["s27.postcondition.2"]),
    ("format_i128", "if low == 0 { 1 }", "if low == 0 { 0 }",
     ["s20.precondition.1", "s21.postcondition.1"]),
    ("unsigned", "limit - 1, qr.high", "limit - 0, qr.high",
     ["s27.termination.1", "s35.assert.1", "s43.postcondition.1"]),
    ("limb_extremes_and_capacity_failure", "short_write == None", "short_write != None", ["s20.assert.1"]),
]


def check_decimal(tool, package, env, report):
    with tempfile.TemporaryDirectory(dir=package.parent) as tmp:
        copy = shutil.copytree(package, Path(tmp) / "itoa", ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        path = copy / "src/itoa.mkt"
        original = path.read_text()
        for item, before, after, suffixes in CONTROLS:
            path.write_text(edit(original, item, before, after))
            key = f"itoa::{item}"
            proc = subprocess.run([tool, "--message-format", "json", "prove", "--native-proofs", "--item", key],
                                  cwd=copy, env=env, text=True, capture_output=True)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            expected = [f"{key}#{suffix}" for suffix in suffixes]
            classes = {row["id"]: row["class"] for row in report["obligations"] if row["id"].startswith(key + "#")}
            require(outcomes(rows, proc.returncode, expected) == list(classes),
                    f"Changed obligation inventory for {key}")
            require(all(row["class"] == classes[row["id"]] for row in rows if row["kind"] == "obligation"),
                    f"Changed obligation class for {key}")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)
