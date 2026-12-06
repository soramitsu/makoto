"""Compile a changed source lift and require the downstream Lean proof to fail."""

import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check_mutations(source, extract, source_name, modules, cases):
    formal = HERE.parents[1]
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=formal, text=True).strip()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
    for old, new, broken in [(None, None, None), *cases]:
        if old is not None and source.count(old) != 1:
            raise ValueError(f"missing unique production mutation site: {old}")
        with tempfile.TemporaryDirectory(prefix="makoto-proof-mutation-") as where:
            directory = Path(where) / "audit/NativeProof"
            directory.mkdir(parents=True)
            for dep in (formal / ".lake/build/lib/lean/audit/NativeProof").glob("*.olean*"):
                if dep.name.split(".olean", 1)[0] not in modules:
                    (directory / dep.name).symlink_to(dep)
            candidate = source if old is None else source.replace(old, new)
            (directory / source_name).write_text(extract(candidate))
            env = {**os.environ, "LEAN_PATH": os.pathsep.join([where, paths])}
            for name in modules:
                unit = directory / f"{name}.lean"
                if unit.name != source_name:
                    unit.write_text((HERE / unit.name).read_text())
                checked = subprocess.run(
                    [lean, "-DwarningAsError=true", "-o", str(unit.with_suffix(".olean")), str(unit)],
                    cwd=where, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                )
                if name == broken:
                    if checked.returncode == 0 or not re.search(
                        rf"{unit.name}:\d+:[1-9]\d*: error(?:\([^)]*\))?:", checked.stdout
                    ):
                        raise ValueError(f"expected the changed {name} proof to fail: {checked.stdout}")
                    break
                if checked.returncode:
                    raise ValueError(f"{name} failed before the expected rejection {broken}: {checked.stdout}")
            if broken is not None:
                print(f"Mutation rejected by {broken}: {old} -> {new}")

