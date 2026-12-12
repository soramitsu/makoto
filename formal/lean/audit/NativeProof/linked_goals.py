"""Bind Lean theorem types to the original rules-2 statements of linked sources."""
import json
from pathlib import Path
import re
import subprocess

from receipt_identity import PRELUDE, canonical, tagged


def observer(work, source, release):
    root = source.parents[4]
    cargo = ["cargo", "build", "--locked", "--offline", "--message-format=json",
             "-p", "makoto-front", "-p", "ukehi"]
    if release:
        cargo.append("--release")
    output = subprocess.check_output(cargo, cwd=root, text=True)
    libs = {m["target"]["name"]: Path(f) for m in map(json.loads, output.splitlines())
            if m["reason"] == "compiler-artifact" for f in m["filenames"] if f.endswith(".rlib")}
    exe = work / "observe"
    cmd = ["rustc", "--edition=2021", "-Dwarnings", source,
           "-o", exe, "-L", f'dependency={libs["makoto_validate"].parent}']
    for name in ("makoto_front", "makoto_validate", "ukehi"):
        cmd += ["--extern", f"{name}={libs[name]}"]
    subprocess.run(cmd, cwd=root, check=True)
    return exe


def verified_statements(definitions, rows):
    prelude = tagged("prelude", PRELUDE.read_bytes())
    defs = tagged("definitions", definitions.encode("utf-8"))
    statements = {}
    for name, digest, statement in rows:
        if name in statements:
            raise ValueError(f"duplicate obligation {name}")
        payload = {"definitions": defs, "prelude": prelude, "rules": 2, "statement": statement}
        if digest != tagged("goal", canonical(payload)):
            raise ValueError(f"incorrect goal digest for {name}")
        statements[name] = statement
    return statements


def fill_theorems(template, statements):
    source = template.read_text(encoding="utf-8")
    for name, statement in statements.items():
        slot = f"@{name}@"
        theorem = re.findall(rf"^theorem (\w+) : {re.escape(slot)} := by$", source, re.MULTILINE)
        if len(theorem) != 1 or source.count(slot) != 1:
            raise ValueError(f"missing unique theorem type for {name}")
        if f"\n  checkNativeProofAxioms ``{theorem[0]}\n" not in source:
            raise ValueError(f"missing axiom check for {name}")
        source = source.replace(slot, statement)
    return source
