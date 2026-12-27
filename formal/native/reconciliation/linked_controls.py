#!/usr/bin/env python3
"""Reject changes to the fetched program and the fixed-width caller.

Use only freshly built, trusted local dependencies from --direct. Lean
imports those objects. Mutations run in a disposable directory and never
replace the positive sources, objects or evidence.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, residual_verify as projected
else:
    import arm
    import residual_verify as projected


def audit(image, proof, lean_bin):
    raw = arm.linked(image)
    rules = (projected.TOOLS / "changes.json").read_bytes()
    changes = json.loads(rules)
    names = set(projected.CATALOG["driver"])
    names.update(row[1] for row in changes["handoffs"])
    modules = {k: (projected.HERE / (k + ".lean")).read_bytes() for k in names}
    originals = json.dumps({k: v.decode() for k, v in modules.items()}, ensure_ascii=False).encode()
    modules["LinkedFlowProof"] = projected.render("flow", raw)
    for name, data in modules.items():
        if (proof / (name + ".lean")).read_bytes() != data:
            raise ValueError("stale positive module " + name)
    edits = json.loads(projected.render("changes", raw, rules, originals))
    expected_names = [row[0] for key in ("flow", "driver", "handoffs") for row in changes[key]]
    if list(edits) != expected_names:
        raise ValueError("inconsistent linked control inventory")
    rejected = {}
    with TemporaryDirectory() as tmp:
        for name, (source, expected) in edits.items():
            file = Path(tmp) / (name + ".lean")
            file.write_bytes(source.encode())
            check = subprocess.run([(lean_bin / "lean").resolve(), "-s65536", "-j1", file],
                                   cwd=tmp, env=dict(os.environ, LEAN_PATH=str(proof.resolve())),
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True, timeout=600)
            if check.returncode != 1 or "error:" not in check.stdout or expected not in check.stdout:
                raise ValueError(f"missing expected rejection of {name}\n" + check.stdout[:900])
            rejected[name] = expected
    return {"batch": sha256(raw).hexdigest(), "rejected": rejected}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("image", "proof", "lean-bin"):
        parser.add_argument("--" + arg, type=Path, required=True)
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
