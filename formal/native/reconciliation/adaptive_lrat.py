#!/usr/bin/env python3
"""Independently bit-blast the unpartitioned ARM64 path equations.

Use Z3 expressions only as an input language. Never use the Z3 solver,
simplifier or bit-blaster to produce the scalar CNFs. A literal tuple
encodes bits least significant first. Literal 1 is fixed true. The
independent RUP checker must validate every refutation.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import z3 as z

if __package__:
    from . import adaptive_proof as proof
    from .adaptive_circuit import Circuit
else:
    import adaptive_proof as proof
    from adaptive_circuit import Circuit

require = proof.require


def obligation(cpu, head, end):
    conditions = list(cpu.path)
    if head:
        conditions.append(z.ULT(proof.I, proof.N))
    claims = [*cpu.safety, *proof.obligations(head, end, cpu)]
    return z.And(*conditions, z.Not(z.And(*claims)))


def certify(expr, folder, solver, replay=False):
    import core_lrat
    cnf = folder / "problem.cnf"
    cert = folder / "refutation.lrat"
    problem = Circuit().dimacs(expr)
    if replay:
        require(not folder.is_symlink() and {cnf, cert} == set(folder.iterdir())
                and all(p.is_file() and not p.is_symlink() for p in (cnf, cert)),
                "unexpected path evidence")
        require(cnf.read_bytes() == problem, "changed path formula")
    else:
        folder.mkdir(parents=True)
        cnf.write_bytes(problem)
        proc = subprocess.run([solver, "-q", "--lrat", "--no-binary", cnf, cert],
                              timeout=120, stdout=subprocess.PIPE)
        require(proc.returncode == 20, f"missing refutation for {folder.name}: {proc.returncode}")
    require(cnf.read_bytes() == problem, "changed DIMACS during proof")
    core_lrat.replay(cnf, cert)
    return [sha256(problem).hexdigest(), sha256(cert.read_bytes()).hexdigest()]


def controls(expr, original):
    """Exercise formula binding, completion and propagation on disposable copies."""
    cnf = (original / "problem.cnf").read_bytes()
    cert = (original / "refutation.lrat").read_bytes()
    prefix, _, end = cert.rstrip().rpartition(b"\n")
    require(end.split()[1:2] == [b"0"], "expected final empty clause")
    fake = end.split()[0] + b" 0 0\n"
    rejected = []
    with TemporaryDirectory(prefix="adaptive-corrupt-") as work:
        root = Path(work)
        for name, problem, proof_bytes, message in [
            ("changed formula", cnf.replace(b"\n1 0\n", b"\n-1 0\n", 1), cert,
             "changed path formula"),
            ("empty proof", cnf, b"", "proof contains no empty clause"),
            ("truncated proof", cnf, prefix, "proof contains no empty clause"),
            ("missing hints", cnf, fake, "clause has no conflict"),
            ("missing hints (native)", cnf, b"\n" * (1024 * 1024) + fake, "no RUP conflict"),
        ]:
            (root / "problem.cnf").write_bytes(problem)
            (root / "refutation.lrat").write_bytes(proof_bytes)
            try:
                certify(expr, root, None, replay=True)
            except ValueError as e:
                require(message in str(e), f"unexpected rejection for {name}: {e}")
                rejected.append(name)
                continue
            raise ValueError("accepted " + name)
    return rejected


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
    require(set(p.name for p in folder.iterdir()) == set(hashes), "unexpected proof directories")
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
                                       caller.PAYMENT_FIRST, caller.RESIDUAL, caller.LEADING},
            "wrong body")
    if args.produce:
        args.produce.mkdir()
    print(json.dumps(audit(raw, args.produce or args.replay, args.cadical, args.mutations), indent=2))


if __name__ == "__main__":
    main()
