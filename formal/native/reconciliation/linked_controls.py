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
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, linked_flow, residual_driver
else:
    import arm
    import linked_flow
    import residual_driver


HANDOFFS = {
    # Each diagnostic identifies the mismatched expression. A timeout,
    # failed import or unrelated elaboration error cannot pass a control.
    "WrongSavedSlot": ("LinkedReturn", "16+j", "15+j", "Stores.address base (15 + j)"),
    "RejectExactEnd": ("LinkedGuard", "if x 3 ≤ k then", "if x 3 < k then", "if x 3 < n then"),
    "ShortPop": ("LinkedExit", "y 31 + 160", "y 31 + 144", "restored y fp lr (y 31 + 144)"),
    "WrongStackArg": ("LinkedAdapter", "then ptr x 7 else", "then ptr x 6 else",
                      "some (lane (ptr x 7) i)"),
    "WrongStatus": ("LinkedMemory", "(ret.x 1).toNat", "(ret.x 0).toNat",
                    "BitVec.ofNat 8 (BitVec.toNat (ret.x 0))"),
    "StaleLedger": ("LinkedSeries", "scratch fuel hi after", "scratch fuel hi m",
                    "series p x slide scratch fuel (blockStart (i + 1)) mem"),
    "RawLedger": ("LinkedService", "readTotals out (x 8) = some (tuple t)",
                  "readTotals out (x 8) = some t", "readTotals out (x 8) = some t"),
}


def handoffs():
    return {module: Path(__file__).with_name(module + ".lean").read_bytes()
            for module, *_ in HANDOFFS.values()}


def mutations(words):
    # This prefix ends after the complete entry branch at PC 82.
    prefix, boundary, _ = linked_flow.proof(words).partition(b"private theorem block751")
    if not boundary:
        raise ValueError("changed block ordering")
    terms = {
        "WrongTarget": (b"block165 block83", b"block83 block83", "Flow false 165 at165"),
        "WrongFallthrough": (b"block165 block83", b"block165 block165", "Flow false (82 + 1) at83"),
        "WrongLiteral": (b"0xaa0803e0", b"0xaa0803e1", "Flow false 987 at987"),
        "WrongHead": (b"84 .checked", b"84 .regular", "loop ctx Adaptive.Head.checked"),
    }
    for name, (old, new, expected) in terms.items():
        if prefix.count(old) != 1:
            raise ValueError("ambiguous flow control " + name)
        yield name, prefix.replace(old, new) + b"\nend NiuePay.A64.Residual.Fetch\n", expected
    targets = {
        "DriverMissingClamp": "BitVec.toNat (lo + width) = min",
        "DriverLocalOffset": "Exit.refusal lo hi out.accepted",
        "DriverShortTail": "BitVec.toNat (blockEnd 15 - blockStart 15) = 16974",
        "DriverStaleBase": "BitVec.toNat (address b c 0 0) =",
        "DriverShapeSuccess": "some (0, 0, m) = some (0, 7, m)",
    }
    for name, source in residual_driver.mutations(words).items():
        yield name, source, targets[name]
    originals = handoffs()
    for name, (module, old, new, expected) in HANDOFFS.items():
        source = originals[module]
        if source.count(old.encode()) != 1:
            raise ValueError("ambiguous handoff control " + name)
        yield name, source.replace(old.encode(), new.encode()), expected


def audit(image, proof, lean_bin):
    raw = arm.linked(image)
    words = struct.unpack("<989I", raw)
    modules = {**residual_driver.modules(words), "LinkedFlowProof": linked_flow.proof(words),
               **handoffs()}
    for name, data in modules.items():
        if (proof / (name + ".lean")).read_bytes() != data:
            raise ValueError("stale positive module " + name)
    rejected = {}
    with TemporaryDirectory() as tmp:
        for name, source, expected in mutations(words):
            file = Path(tmp) / (name + ".lean")
            file.write_bytes(source)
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
