#!/usr/bin/env python3
"""Recompute the batch refinement conditions from independent Capstone effects.

Use the same entry assumptions, loop invariants, abstract row specification,
selector specification and cut obligations as adaptive_proof.py. None of the
symbolic paths, arithmetic operations or branch predicates are taken from
adaptive_cpu.CPU.step. Replay each scalar path with the independent RUP checker.
The separate memory and Lean proofs cover ABI validity and composition.
"""
import argparse
from collections import Counter
from copy import copy
import json
import sys
from pathlib import Path
from types import SimpleNamespace

import z3 as z

if __package__:
    from . import path_evidence
    from . import adaptive_circuit, isa_crosscheck as independent, adaptive_proof as proof
    from .isa_crosscheck_spec import check, const, resize
    from .isa_crosscheck_symbolic import physical, cpu
else:
    import path_evidence
    import adaptive_circuit
    import isa_crosscheck as independent
    import adaptive_proof as proof
    from isa_crosscheck_spec import check, const, resize
    from isa_crosscheck_symbolic import physical, cpu


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

FRAME, HEADS = proof.LAYOUTS[989]
ENTRY = independent.BASE + independent.REGIONS["batch"][0]
STACK = physical(cpu.SP)
LEDGER = physical(cpu.LEDGER)
COLUMNS = [physical(cpu.Address("data", i)) for i in range(8)]
DESCRIPTORS = [physical(cpu.Address("desc", i)) for i in range(8)]


def delta(address, base):
    diff = z.simplify(address - base)
    return diff.as_signed_long() if z.is_bv_value(diff) else None


class State:
    def __init__(self, root):
        init = (proof.invariant(root, proof.D, proof.I) if root else
                cpu.CPU(proof.LENS, proof.S, proof.ROW, None, FRAME))
        self.reg = {"sp": STACK + init.sp}
        self.reg.update({f"x{k}": physical(v) for k, v in init.x.items()})
        self.reg.update({f"q{k}": resize(v, 128) for k, v in init.v.items()})
        self.stack = {k: physical(v) for k, v in init.stack.items()}
        self.out = {}
        self.path = []
        self.safety = []
        self.reads = set()
        self.kinds = init.kinds
        self.lengths = init.lengths

    def fork(self, predicate):
        child = copy(self)
        for key in ("reg", "stack", "out", "safety", "reads"):
            setattr(child, key, getattr(self, key).copy())
        child.path = self.path + [predicate]
        return child

    def transfer(self, address, n, value, level):
        at = delta(address, STACK)
        if at is not None:
            check(n in (8, 16) and at % n == 0 and level <= at and
                  at + n <= (8 if value is None else 0), "stack bounds")
            if value is not None:
                for j in range(0, n, 8):
                    self.stack[at+j] = z.Extract(8*j+63, 8*j, value)
            elif n == 16:
                return z.Concat(self.stack[at+8], self.stack[at])
            else:
                return self.stack[at]
            return
        at = delta(address, LEDGER)
        if at is not None:
            check(n == 8 and at % 8 == 0 and 0 <= at < 96, "ledger bounds")
            if value is not None:
                check(at == len(self.out)*8, "out of order publication")
                self.out[at] = value
                return
            return self.out.get(at, proof.S[at//8])
        check(value is None, "non-private write")
        for i, desc in enumerate(DESCRIPTORS):
            at = delta(address, desc)
            if at is not None:
                check(n == 8 and at in (0, 8), "descriptor bounds")
                return self.lengths[i] if at else COLUMNS[i]
        at = delta(address, COLUMNS[0])
        if at is not None:
            check(0 <= at and at + n <= 257, "SIMD bounds")
            self.safety.append(z.UGE(self.lengths[0], at+n))
            self.reads.update(range(at, at+n))
            return self.kinds[at] if n == 1 else z.Concat(*reversed(self.kinds[at:at+n]))
        for i, base in enumerate(COLUMNS):
            size = 1 if i in (0, 7) else 8
            if delta(address, base + (proof.I << (3 if size == 8 else 0))) == 0:
                check(n == size, "wrong column width")
                self.safety.append(z.ULT(proof.I, self.lengths[i]))
                return proof.ROW[i]
        raise ValueError("unaccounted read address")

    def step(self, op):
        bindings = [(v, self.reg[k]) for k, v in op.inputs.items()]

        def lift(term):
            return z.substitute(term, *bindings) if bindings else term

        old = delta(self.reg["sp"], STACK)
        new = delta(lift(op.changes["sp"]), STACK) if "sp" in op.changes else old
        check(new is not None and -FRAME <= new <= 0 and new % 16 == 0, "frame bounds")
        for access in op.memory:
            word = self.transfer(lift(access.address), access.size,
                                 lift(access.value) if access.write else None, min(old, new))
            if not access.write:
                bindings.append((access.value, word))
        self.reg.update({k: lift(v) for k, v in op.changes.items() if k != "pc"})
        if old < new:
            self.stack = {k: v for k, v in self.stack.items() if k >= new}
        return lift(op.changes["pc"])

    def project(self, end):
        # The source proof distinguishes pointer tags from integers. Check
        # each tag numerically against its own arbitrary base before retyping.
        state = SimpleNamespace(frame=FRAME, heads=HEADS, sp=delta(self.reg["sp"], STACK),
                                path=self.path, out=self.out, stack=self.stack.copy(),
                                x={int(k[1:]): v for k, v in self.reg.items() if k.startswith("x")},
                                v={int(k[1:]): v for k, v in self.reg.items() if k.startswith("q")})
        expected = (proof.invariant(end, proof.D, proof.I) if end != -1 else
                    SimpleNamespace(x={}, stack={0: cpu.Address("desc", 7)}))
        for actual, wanted in ((state.x, expected.x), (state.stack, expected.stack)):
            for key, tag in wanted.items():
                if isinstance(tag, cpu.Address):
                    check(delta(actual[key], physical(tag)) == 0, "different pointer at cut")
                    actual[key] = tag
        return state


def selector(expr, kinds):
    # Reassociate full 64-bit additions only. Require exactly one term
    # for every adjacent pair, and prove its width and value independently.
    def split(term):
        check(term.size() == 64, "partial selector sum")
        if z.is_app_of(term, z.Z3_OP_BADD):
            for child in term.children():
                yield from split(child)
        else:
            yield term

    expected = {frozenset((a, b)): z.If(a == b, const(0), const(1))
                for a, b in zip(kinds, kinds[1:])}
    equal = []
    for term in split(z.simplify(expr, flat=False)):
        pair = frozenset(z.z3util.get_vars(term))
        check(pair in expected, "unexpected or duplicate selector term")
        equal.append(term == expected.pop(pair))
    check(not expected and len(equal) == 256, "missing selector term")
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(z.Not(z.And(*equal)))
    check(solver.check() == z.unsat, "wrong selector contribution")


def explore(ops, root, visited):
    pending = [(root, State(root), frozenset())]
    while pending:
        pc, s, history = pending.pop()
        if history and pc in HEADS:
            yield pc, s
            continue
        check(pc not in history and 0 <= pc < len(ops), "unaccounted edge")
        visited.add(pc)
        op = ops[pc]
        if pc == 749:
            check(s.reads == set(range(257)), "selector inputs")
            selector(s.reg["x8"], s.kinds)
            s.reg["x8"] = proof.SAMPLE
        target = s.step(op)
        if op.ins.mnemonic == "ret":
            s.safety.append(target == z.BitVec("saved_x30", 64))
            yield -1, s
            continue
        if op.conditional:
            check(z.is_app_of(target, z.Z3_OP_ITE), "branch predicate")
            cond, yes, no = target.children()
            edges = [(yes, s.fork(cond)), (no, s.fork(z.Not(cond)))]
        else:
            edges = [(target, s)]
        for dest, child in edges:
            dst = delta(dest, const(ENTRY))
            check(dst is not None and dst % 4 == 0, "unknown destination")
            pending.append((dst//4, child, history | {pc}))



class Circuit(adaptive_circuit.Circuit):
    """Additional little-endian gates for the independent flag operands."""
    def translate(self, expr, width):
        op = expr.decl().kind()
        if op == z.Z3_OP_SIGN_EXT:
            bits = self.word(expr.arg(0))
            return bits + (bits[-1],) * expr.params()[0]
        if op == z.Z3_OP_BSHL:
            check(z.is_bv_value(expr.arg(1)), "nonconstant shift")
            count = min(width, expr.arg(1).as_long())
            return (-1,) * count + self.word(expr.arg(0))[:width-count]
        return super().translate(expr, width)


def certify(formula, directory, cadical, timeout):
    return path_evidence.certify(Circuit().dimacs(formula), directory, cadical, timeout)


def audit(ops, directory, cadical, timeout):
    if cadical:
        directory.mkdir()
    check(directory.is_dir() and not directory.is_symlink(), "invalid proof directory")
    visited = set()
    counts = Counter()
    certs = {}
    for root in (0, *HEADS):
        for i, (end, run) in enumerate(explore(ops, root, visited)):
            state = run.project(end)
            assumptions = list(run.path)
            if root:
                assumptions.append(z.ULT(proof.I, proof.N))
            claims = [*run.safety, *proof.obligations(root, end, state)]
            formula = z.And(*assumptions, z.Not(z.And(*claims)))
            label = f"{root}-{i}-" + ("return" if end == -1 else str(end))
            print(f"Checking {label}", file=sys.stderr, flush=True)
            certs[label] = certify(formula, directory / label, cadical, timeout)
            counts[f"{root}->{end}"] += 1
    check(visited == set(range(989)) and counts.total() == 60 and len(certs) == 60,
          "incomplete coverage")
    path_evidence.inventory(directory, set(certs))
    return dict(words=len(visited), paths=counts, certificates=certs, rup=len(certs), selector_pairs=256)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--proof", type=Path, required=True,
                        help="existing evidence for replay, or a new directory with --cadical")
    parser.add_argument("--cadical", type=Path, help="trusted prover for new evidence")
    parser.add_argument("--timeout", type=int, default=600, help="per-goal timeout in seconds")
    args = parser.parse_args()
    check(0 < args.timeout <= 3600, "invalid timeout")
    image_hash, bodies = independent.image(args.image)
    operations = independent.decode(bodies["batch"], ENTRY)
    report = audit(operations, args.proof, args.cadical, args.timeout)
    print(json.dumps(dict(report, image_sha256=image_hash, batch_sha256=path_evidence.digest(bodies["batch"])),
                     indent=2))

