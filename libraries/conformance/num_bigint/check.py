"""Check signed lengths with the full 0.2 slice domain enabled."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import check_coverage, require

HERE = Path(__file__).resolve().parent


def check_wide_slices(program, package, env, original):
    # A 0.2 manifest alone keeps the 0.1 slice bound for programs with no
    # 0.2 constructs. The harness uses a clock observation to select the
    # full length domain. Only generate proofs. No clock read is executed.
    with tempfile.TemporaryDirectory(prefix="bigint-width-") as tmp:
        root = Path(tmp).resolve()
        lib, app = root / package.name, root / "harness"
        shutil.copytree(package, lib, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        (app / "src").mkdir(parents=True)
        shutil.copyfile(HERE / "Kamotsu.toml.in", app / "Kamotsu.toml")
        shutil.copyfile(HERE / "main.mkt", app / "src/main.mkt")
        report = root / "wide.json"
        subprocess.run([program, "--package", app, "proof-coverage", "--report", report],
                       cwd=root, env=env, check=True)
        linked = json.loads(report.read_bytes())
        check_coverage("harness", linked, original["total"])

        def keys(coverage):
            return [(r["id"], r["class"]) for r in coverage["obligations"]]

        require(linked["profile"] == "makoto-linear/4" and keys(original) == keys(linked),
                "Changed linked bigint goal inventory or profile")

        source = lib / "src/signed_le.mkt"
        original_text = source.read_text(encoding="utf-8")

        def check_edit(function, before, after, failure):
            source.write_text(edit(original_text, function, before, after), encoding="utf-8")
            item = "signed_le::" + function
            inventories = []
            for folder, expected in ((lib, []), (app, [item + "#" + failure])):
                proc = subprocess.run([program, "--message-format", "json", "--package", folder,
                                       "prove", "--native-proofs", "--item", item],
                                      cwd=root, env=env, capture_output=True, text=True)
                rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
                inventories.append(outcomes(rows, proc.returncode, expected))
            require(inventories[0] == inventories[1], f"Changed {item} control inventory")

        # Both edits pass on 0.1 slices. The wider program admits a full
        # word of bytes and must reject each edit for the expected reason.
        line = "let n = biguint::significant_len(&magnitude);"
        check_edit("encoded_len", line, "assert magnitude.len() < usize::MAX;\n    " + line,
                   "s0.assert.1")
        check_edit("write", "if n == 0 || start >", "if start >", "s42.postcondition.1")
        print(f"num_bigint replayed {linked['total']} linked 0.2 obligations. "
              "Both unsafe edits reopened the expected goals on wide slices.", flush=True)
