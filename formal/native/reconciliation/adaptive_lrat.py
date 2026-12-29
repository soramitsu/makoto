#!/usr/bin/env python3
"""Independently bit-blast the unpartitioned ARM64 path equations.

Use Z3 expressions only as an input language. Never use the Z3 solver,
simplifier or bit-blaster to produce the scalar CNFs. A literal tuple
encodes bits least significant first. Literal 1 is fixed true. The
independent RUP checker must validate every refutation.
"""
from hashlib import sha256
from pathlib import Path
import z3 as z

if __package__:
    from . import adaptive_proof as proof, path_evidence
    from .adaptive_circuit import Circuit
else:
    import adaptive_proof as proof
    import path_evidence
    from adaptive_circuit import Circuit

require = proof.require


def obligation(cpu, head, end):
    conditions = list(cpu.path)
    if head:
        conditions.append(z.ULT(proof.I, proof.N))
    claims = [*cpu.safety, *proof.obligations(head, end, cpu)]
    return z.And(*conditions, z.Not(z.And(*claims)))


def certify(expr, folder, solver, replay=False):
    require(replay == (solver is None), "choose generation or replay")
    return path_evidence.certify(Circuit().dimacs(expr), folder, solver, 120)


def controls(expr, original):
    """Regenerate the formula independently for every path control."""
    return path_evidence.controls(lambda: Circuit().dimacs(expr), original)


def audit(raw, folder, solver=None, mutations=False):
    """Certify or replay the exact formulas. A separate proof per syntactic path."""
    import struct
    words = struct.unpack(f"<{len(raw)//4}I", raw)
    _, heads = proof.LAYOUTS[len(words)]
    seen, hashes, rejected = set(), {}, []
    for start in (0, *heads):
        for i, (end, cpu) in enumerate(proof.paths(words, start, seen)):
            name = f"{start}-{i}-{'return' if end == -1 else end}"
            claim = obligation(cpu, start, end)
            hashes[name] = certify(claim, folder / name, solver, replay=solver is None)
            if mutations and start == 0 and i == 0:
                rejected = controls(claim, folder / name)
    require(seen == set(range(len(words))), "incomplete instruction coverage")
    path_evidence.inventory(folder, set(hashes))
    report = {"body": sha256(raw).hexdigest(), "paths": len(hashes), "certificates": hashes}
    if mutations:
        report["rejected"] = rejected
    return report


def main():
    import argparse
    import json
    if __package__:
        from . import arm, adaptive_caller as caller
    else:
        import arm
        import adaptive_caller as caller

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True, help="the retained Mach-O executable")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--produce", type=Path, help="new directory for DIMACS and LRAT")
    mode.add_argument("--replay", type=Path, help="recompute each formula and check archived LRAT")
    parser.add_argument("--cadical", type=Path, help="trusted local solver, only for --produce")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    if bool(args.produce) != bool(args.cadical):
        parser.error("--cadical and --produce must be used together")
    raw = arm.linked(args.image)
    require(sha256(raw).hexdigest() in {caller.GUARDED, caller.OPTIMIZED,
                                       caller.PAYMENT_FIRST, caller.RESIDUAL, caller.LEADING, caller.COLLECTED},
            "wrong body")
    if args.produce:
        args.produce.mkdir()
    print(json.dumps(audit(raw, args.produce or args.replay, args.cadical, args.mutations), indent=2))


if __name__ == "__main__":
    main()
