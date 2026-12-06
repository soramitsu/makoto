"""Compare actual Lowering::insert and HashMap operations to a linear-scan oracle."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from evidence_decoder import declaration, item

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
CONTROLS = (
    ("cache hit", "return *id;", "return *id + 1;", "returned ID at operation"),
    ("wrong append", "self.formulas.push(formula.clone());", "self.formulas.push(Formula::Constant(false));", "node at ID"),
    ("wrong cache ID", "self.interned.insert(formula, id);", "self.interned.insert(formula, id + 1);", "cache at ID"),
    ("wrong keep", "Formula::Not(inner) => return inner,", "Formula::Not(inner) => return inner + 1,", "returned ID at operation"),
)


def production():
    source = SOURCE.read_text()
    aliases = [re.search(rf"^type {name} = [^;]*;", source, re.M)[0] for name in ("Row", "Id")]
    layout = re.search(r"^struct Lowering<'a> \{(.*?)^\}", source, re.M | re.S)[1]
    fields = [re.search(rf"^    {name}: [^\n]+,$", layout, re.M)[0]
              for name in ("formulas", "interned")]
    return "\n".join([*aliases, declaration(source, "enum", "Formula"),
                      "struct Lowering {", *fields, "}", "impl Lowering {", item(source, "insert"), "}"])


def run(path, body):
    method = path / "insert.rs"
    method.write_text(body)
    binary = path / "intern-check"
    subprocess.run(["rustc", "--edition=2024", "-Dwarnings", HERE / "intern_cases.rs", "-o", binary],
                   env={**os.environ, "MAKOTO_INTERN_METHOD": str(method)}, check=True)
    return subprocess.run([binary], capture_output=True, text=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutations", action="store_true")
    options = cli.parse_args()
    body = production()
    with tempfile.TemporaryDirectory(prefix="makoto-intern-") as tmp:
        folder = Path(tmp)
        result = run(folder, body)
        if result.returncode:
            raise RuntimeError(result.stderr)
        print(result.stdout.strip(), flush=True)
        if options.mutations:
            for name, old, new, diagnostic in CONTROLS:
                if body.count(old) != 1:
                    raise ValueError(f"expected unique production mutation for {name}")
                result = run(folder, body.replace(old, new))
                if result.returncode == 0 or diagnostic not in result.stderr:
                    raise RuntimeError(f"expected oracle rejection for {name}: {result.stderr}")
                print(f"Compiled control rejected: {name}", flush=True)


if __name__ == "__main__":
    main()
