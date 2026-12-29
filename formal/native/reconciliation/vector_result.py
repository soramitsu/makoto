#!/usr/bin/env python3
"""Refine the grouped scalar machine paths to the existing row equations.

Use the access checker on the same linked words, giving every indexed load
its exact row field. The selector may choose either fast loop. Both must
implement row_step and publish. The checked loop uses the opening ledger
directly. Fast loops accumulate deltas under the ROOM predicate, then
publish the accepted prefix on both failure and normal completion.

This is an inductive, local path proof with Z3 and the Capstone effects as
trusted inputs. The row and merge equations come from adaptive_proof.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

import z3 as z

if __package__:
    from . import adaptive_proof as spec, vector_scalar as scalar
else:
    import adaptive_proof as spec
    import vector_scalar as scalar

mem, check, const = scalar.mem, scalar.check, scalar.const
CHECKED, MIXED, REGULAR = scalar.HEADS
# Physical fields in arm.FIELDS order. Integer offsets are from the scalar SP.
DIRECT = (392, 344, 336, "x23", "x21", "x4", "x30", "x25", "x26", "x24", "x2", "x6")
DELTAS = (392, 344, 336, "x20", "x28", "x14", "x17", "x24", "x26", 416, "x19", "x21")
ORIGINAL = {248: 7, 256: 3, 272: 4, 288: 5, 304: 6}
OPEN = [mem.fresh() for _ in spec.S]
LIVE = [mem.fresh() for _ in spec.D]
POST = [mem.fresh() for _ in spec.D]
ROW = [mem.fresh(v.size()) for v in spec.ROW]
BIND = list(zip(spec.S+spec.ROW, OPEN+ROW, strict=True)) + [(spec.N, scalar.N)]
ROOM = z.substitute(spec.ROOM, *BIND)


def equation(head):
    status, values = spec.row_step(LIVE, head == CHECKED)
    return z.substitute(status, *BIND), [z.substitute(v, *BIND) for v in values]


def slots(head, values):
    layout = DIRECT if head == CHECKED else DELTAS
    fields = dict(zip(layout, values, strict=True))
    if head != CHECKED:
        fields.update({at: OPEN[j] for at, j in ORIGINAL.items()})
    return fields


def read(state, key):
    return state.regs[key] if isinstance(key, str) else state.read(key-scalar.FRAME, 8)


def carry_rules():
    """Prove the ADD carry test as bit 64 of a widened sum.

    Rewrite each contribution separately before combining the two scheduled
    carries. This avoids asking a solver to infer which carries correspond
    across a nested 128-bit merge. CSET writes a W register and ADC adds
    the carry as a 64-bit word.
    """
    x, y = z.BitVecs("carry_x carry_y", 64)
    rules = []
    for width in (32, 64):
        machine = z.If(z.ULE(x, x+y), const(0, width), const(1, width))
        model = z.ZeroExt(width-1, z.Extract(64, 64, z.ZeroExt(1, x)+z.ZeroExt(1, y)))
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=30000)
        solver.add(machine != model)
        check(solver.check() == z.unsat, "unproved scalar carry identity")
        for d in (LIVE, POST):
            inputs = ([(d[4], d[6])] if width == 32 else
                      [(d[4]+d[6], d[2]), (d[4], OPEN[4]), (d[6], OPEN[6])])
            for left, right in inputs:
                rules.append(tuple(z.simplify(z.substitute(e, (x, left), (y, right)), bv_sort_ac=True)
                                   for e in (machine, model)))
    return rules


class Counterexample(ValueError):
    pass


class Result(scalar.Suffix):
    def __init__(self, code, base):
        super().__init__(code, base)
        self.refutations = 0
        self.carries = carry_rules()
        self.equations = {h: equation(h) for h in scalar.HEADS}

    def initial(self, root):
        self.root = root
        s = super().initial(root)
        if root == 0:
            for j, v in enumerate(OPEN):
                s.write(scalar.LEDGER+8*j, v)
        else:
            for key, v in slots(root, LIVE).items():
                if isinstance(key, str):
                    s.regs[key] = v
                else:
                    s.write(key-scalar.FRAME, v)
        return s

    def step(self, s, op):
        if self.pc == 1243:
            # Factor the success publication at the first word shared by
            # both fast loops and the empty fast suffix. Check the incoming
            # ledger, then prove the machine merge for arbitrary new limbs.
            check(self.root != CHECKED and s.written == 0, "unexpected fast completion")
            if self.root:
                code, values = self.equations[self.root]
                claims = [code == 0, scalar.ROW+1 == scalar.N]
            else:
                values = [*OPEN[:3], *([const(0)]*4), *OPEN[7:]]
                claims = [mem.VALID, scalar.N == 0, ROOM]
            claims.extend(read(s, k) == v for k, v in slots(REGULAR, values).items())
            self.equate(s, self.root, 1243, claims)
            for k, v in zip(DELTAS, POST, strict=True):
                if isinstance(k, str):
                    s.regs[k] = v
                else:
                    s.write(k-scalar.FRAME, v)
            s.success_merge = True
        return super().step(s, op)

    def transfer(self, s, op, values, bottom):
        super().transfer(s, op, values, bottom)
        if self.pc in scalar.READS:
            variable, old = values[-1]
            field = ROW[scalar.READS[self.pc]]
            check(old.size() == field.size(), "row width")
            values[-1] = variable, field

    def equate(self, state, root, end, claims):
        if end == -1 and root != CHECKED:
            claims = [z.substitute(z.simplify(c, bv_sort_ac=True), *self.carries) for c in claims]
        bad = z.And(*state.facts, z.Not(z.And(*claims)))
        cases = [bad]
        if root == MIXED and end != -1:
            # Normalize inactive additions on well-formed rows and prove
            # the complement too. Malformed rows stay in the domain.
            k, _, _, w, n, *_ = ROW
            cases = [z.substitute(bad, (k, const(0, 8)), (n, const(0))),
                     z.substitute(bad, (k, const(1, 8)), (w, const(0))),
                     z.And(bad, z.Not(z.Or(z.And(k == 0, n == 0), z.And(k == 1, w == 0))))]
        for case in cases:
            solver = z.SolverFor("QF_BV")
            solver.set(timeout=120000)
            solver.add(case)
            result = solver.check()
            if result == z.sat:
                raise Counterexample(f"scalar result {root}->{end}: {str(solver.model())[:400]}")
            check(result == z.unsat, f"inconclusive scalar result {root}->{end}")
            self.refutations += 1

    def edge(self, s, root, head):
        super().edge(s, root, head)
        if not root:
            values = OPEN if head == CHECKED else [*OPEN[:3], *([const(0)]*4), *OPEN[7:]]
            claims = [z.Not(ROOM) if head == CHECKED else ROOM]
        else:
            status, values = self.equations[root]
            claims = [status == 0]
        claims.extend(read(s, key) == val for key, val in slots(head, values).items())
        self.equate(s, root, head, claims)

    def finish(self, s, root, target):
        super().finish(s, root, target)
        count, status = s.regs["x0"], s.regs["x1"]
        if getattr(s, "success_merge", False):
            claims = [status == 0, count == scalar.N]
            expected = [z.substitute(v, *BIND) for v in spec.publish(POST, scalar.N)]
        elif not root:
            claims = [count == 0, status == z.If(mem.VALID, const(0), const(7)),
                      z.Or(z.Not(mem.VALID), scalar.N == 0)]
            expected = OPEN
        else:
            code, advanced = self.equations[root]
            accepted = status == 0
            last = z.If(accepted, scalar.N, scalar.ROW)
            claims = [status == code, count == last, z.Implies(accepted, scalar.ROW+1 == scalar.N)]
            expected = [z.If(accepted, a, b) for a, b in zip(advanced, LIVE, strict=True)]
            if root != CHECKED:
                claims.append(z.Not(accepted))
                expected = [z.substitute(v, *BIND) for v in spec.publish(LIVE, scalar.ROW)]
        claims.extend(s.read(scalar.LEDGER+8*j, 8) == v for j, v in enumerate(expected))
        self.equate(s, root, -1, claims)


MUTATIONS = (
    ("capacity", 0, 52, 0xb140839f, 0xb1407f9f),
    ("maintenance flags", 91, 107, 0x7a440920, 0x7a450920),
    ("receipt overflow", 91, 111, 0xb100051f, 0xb100091f),
    ("scheduled carry", 91, 115, 0xba1f010b, 0xab1f010b),
    ("conservation priority", 91, 1456, 0x52800021, 0x52800041),
    ("credit amount", 957, 1001, 0xab1c011c, 0xab1c015c),
    ("payment carry", 957, 999, 0x9a933673, 0x9a932673),
    ("payment count", 1012, 1051, 0x91000738, 0x91000b38),
    ("completion merge", 957, 1245, 0x1a9f37e9, 0x1a9f27e9),
    ("failure merge", 957, 1414, 0xf940afeb, 0xf940abeb),
)


def controls(proof):
    rejected = {}
    for label, root, pc, old, new in MUTATIONS:
        code = proof.code.copy()
        check(bytes(code[pc].bytes) == struct.pack("<I", old), "stale result control")
        replacement, = mem.decode(struct.pack("<I", new), proof.base+4*pc)
        code[pc] = replacement.ins
        trial = Result(code, proof.base)
        trial.effects = {k: v for k, v in proof.effects.items() if k != pc}
        try:
            trial.explore(root)
        except Counterexample:
            check(pc in trial.visited, "counterexample before changed word")
            rejected[label] = pc
        else:
            raise ValueError(f"accepted scalar result mutation at {pc}")
    return rejected


def audit(image: Path, kind: str, *, mutations=False):
    linked, start, batch, depth = scalar.vector_entry.load_image(image, kind)
    base, raw = scalar.arm.unique(linked, "_mk_fn7")
    check(depth == scalar.FRAME+scalar.CALLER, "wrong joint frame")
    scalar.check_call(batch, start, base)
    scalar.spans()
    proof = Result(scalar.decode(raw, base), base)
    result = proof.run()
    result.update(kind=kind, image_sha256=sha256(linked.data).hexdigest(), entry=start,
                  batch_sha256=sha256(batch).hexdigest(), scalar_sha256=sha256(raw).hexdigest(),
                  scalar_entry=base, solver=z.get_version_string(), carry_identities=2,
                  result_refutations=proof.refutations)
    if mutations:
        result["mutations"] = controls(proof)
    return result


def observe(op, *args):
    """Return Z3 observations for the native scalar result checks."""
    if op == "row":
        fields, full = args
        bindings = [(v, const(n, v.size())) for v, n in zip(ROW, fields, strict=True)]
        bindings += [(v, const(-1 if i in full else 0)) for i, v in enumerate(LIVE)]
        return mem.evaluate(equation(CHECKED)[0], bindings).as_long()
    proof = Result([], 0)
    root = MIXED if op == "kind" else REGULAR
    state = proof.initial(root)
    if op == "slots":
        return all(z.eq(read(state, key), limb) for key, limb in slots(root, LIVE).items())
    if op == "prefix":
        state.facts += (scalar.ROW + args[0] == scalar.N,)
        claim = scalar.N == scalar.ROW + args[1]
    elif op == "kind":
        claim = z.Or(*(ROW[0] == v for v in args))
    elif op == "carries":
        a, b, c = (LIVE[i] for i in args[:3])
        first = z.If(z.ULT(b+c, b), const(1), const(0))
        second = z.If(z.ULT(b+c+a, b+c), const(1), const(0))
        claim = z.ULE(first+second, args[3])
    else:
        raise ValueError("unknown result control")
    try:
        proof.equate(state, root, root if root == MIXED else -1, [claim])
    except Counterexample:
        return "counterexample"


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        if __package__:
            from .vector_control import exercise
        else:
            from vector_control import exercise
        print(exercise("result", observe))
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=scalar.vector_entry.PINS, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
