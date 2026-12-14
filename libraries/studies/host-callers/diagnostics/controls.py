"""Reopen one postcondition per source edit on the full configuration export."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import isolated_env, require
from report import inventory, read_export


CONTROLS = [
    ("operator_profile", "read", "length == 0", "length == 1", "s19.postcondition.1"),
    ("operator_profile", "read_policy", "length >= 4096", "length > 4096", "s14.postcondition.1"),
    ("handshake_config", "ticket_window", "minimum < lifetime", "minimum <= lifetime", "s9.postcondition.1"),
    ("handshake_config", "puzzle", "difficulty <= 32", "difficulty <= 33", "s29.postcondition.1"),
    ("nexus_baseline", "defaults", "commit_window_slots: 2", "commit_window_slots: 1", "s1.postcondition.1"),
    ("quantity", "parse_decimal", "data[start] == 48", "data[start] == 49", "s81.postcondition.2"),
    ("quantity", "write_decimal", "if !valid(value) {\n        return None;",
     "if !valid(value) {\n        return Some(0usize);", "s4.postcondition.1"),
    ("quantity", "at_most", "return false;", "return true;", "s8.postcondition.1"),
]


def run(tool, source, work):
    name, _, tree, original = read_export(source)
    require(name == "iroha_config", "Expected the configuration trial")
    for manifest in source.glob("*/Kamotsu.toml"):
        shutil.copytree(manifest.parent, work / manifest.parent.name,
                        ignore=shutil.ignore_patterns("Kamotsu.lock", "target"))
    require(inventory(work)[2] == tree, "Unexpected copy of the linked configuration source")
    env = isolated_env(work)
    env.setdefault("KAMOTSU_JOBS", "2")
    for module, item, before, after, suffix in CONTROLS:
        package = "iroha_primitives" if module == "quantity" else name
        path = work / package / "src" / (module + ".mkt")
        body = path.read_text()
        call = f"{module}::{item}"
        ids = [key for key in original if key.startswith(call + "#")]
        require(ids and all(original[key]["replayed"] for key in ids), f"Unproved original item {call}")
        path.write_text(edit(body, item, before, after))
        try:
            proc = subprocess.run([tool, "--message-format", "json", "--package", work / name,
                                   "prove", "--native-proofs", "--item", call],
                                  cwd=work, env=env, text=True, capture_output=True)
        finally:
            path.write_text(body)
            (work / name / "Kamotsu.lock").unlink(missing_ok=True)
        expected = f"{call}#{suffix}"
        rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
        require(outcomes(rows, proc.returncode, [expected]) == ids, f"Changed inventory in {call}")
        print(f"Changing {before!r} reopened {expected}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[3] / "target/release/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-reader-controls-") as tmp:
        run(args.kamotsu.resolve(), args.export.resolve(), Path(tmp).resolve())


if __name__ == "__main__":
    main()
