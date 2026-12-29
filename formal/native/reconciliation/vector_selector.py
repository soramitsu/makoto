#!/usr/bin/env python3
"""Check the 257-byte kind selector and the dispatch of the scalar suffix.

Replay the single straight-line SIMD fragment with initialized spills and
little-endian byte loads. The existing independent selector checker must
identify exactly 256 full-width additions of adjacent kind inequalities.
Then generalize their sum to an arbitrary count at the CMP and prove the
dispatch against adaptive_proof.MIXED along every entry path.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

import z3 as z

if __package__:
    from . import adaptive_proof as spec, isa_crosscheck_paths as paths, vector_scalar as scalar
else:
    import adaptive_proof as spec
    import isa_crosscheck_paths as paths
    import vector_scalar as scalar

mem, check = scalar.mem, scalar.check
SAMPLE = mem.fresh()
MIXED = z.substitute(spec.MIXED, (spec.SAMPLE, SAMPLE), (spec.N, scalar.N))


def selector(effects):
    """Compute the adjacent-kind sum, independently of the arbitrary choice
    used for memory safety. The actual spill loads must find initialized
    128-bit cells at their exact byte offsets.
    """
    kinds = [mem.fresh(8) for _ in range(257)]
    stack = {}
    regs = {"sp": scalar.BASE-scalar.FRAME, "x8": mem.COLS[0], "x9": mem.COLS[0]}
    for pc in range(350, 927):
        op = effects[pc]
        check(mem.offset(op.changes["pc"], mem.const(op.ins.address)) == 4, "selector branch")
        env = [(v, regs[key]) for key, v in op.inputs.items()]

        def put(v):
            return z.substitute(v, *env) if env else v

        for item in op.memory:
            addr = put(item.address)
            at = mem.offset(addr, scalar.BASE-scalar.FRAME)
            if at is not None:
                check(item.size == 16 and at % 16 == 0 and 0 <= at <= 464, "selector spill")
                if item.write:
                    stack[at] = put(item.value)
                else:
                    env.append((item.value, stack[at]))
            else:
                at = mem.offset(addr, mem.COLS[0])
                check(not item.write and at is not None and 0 <= at <= 257-item.size, "selector read")
                data = kinds[at:at+item.size]
                env.append((item.value, z.Concat(*reversed(data)) if len(data) > 1 else data[0]))
        for key, value in op.changes.items():
            if key == "pc":
                continue
            regs[key] = put(value)

    paths.selector(regs["x8"], kinds)


class Dispatch(scalar.Suffix):
    def step(self, s, op):
        if self.pc == 350:
            self.prove(s, z.And(s.regs["x8"] == mem.COLS[0], s.regs["x9"] == mem.COLS[0],
                               s.regs["sp"] == scalar.BASE-scalar.FRAME, z.UGE(scalar.N, 1024)),
                       "sample entry")
        elif self.pc == 927:
            s.regs["x8"] = SAMPLE
        return super().step(s, op)

    def edge(self, s, root, head):
        super().edge(s, root, head)
        if head in (957, 1012):
            self.prove(s, MIXED == (head == 957), "wrong scalar selector choice")


def controls(proof):
    rejected = {}
    for pc, old, new, reason in (
        (64, 0xf11002df, 0xf10ffedf, "sample entry"),
        (924, 0x4ee08420, 0x4ee08400, "unexpected or duplicate selector term"),
        (927, 0xf101811f, 0xf1017d1f, "wrong scalar selector choice"),
    ):
        check(bytes(proof.code[pc].bytes) == struct.pack("<I", old), "stale selector mutation")
        replacement, = mem.decode(struct.pack("<I", new), proof.base+4*pc)
        code = proof.code.copy()
        code[pc] = replacement.ins
        trial = Dispatch(code, proof.base)
        trial.effects = proof.effects.copy()
        trial.effects[pc] = replacement
        try:
            if pc == 924:
                selector(trial.effects)
            else:
                trial.explore(0)
        except ValueError as e:
            check(reason in str(e) and "unknown" not in str(e), f"unexpected selector failure {pc}: {e}")
            rejected[str(pc)] = str(e)
        else:
            raise ValueError(f"accepted selector mutation {pc}")
    return rejected


def audit(image: Path, kind: str, *, mutations=False):
    linked, start, batch, depth = scalar.vector_entry.load_image(image, kind)
    base, raw = scalar.arm.unique(linked, "_mk_fn7")
    check(depth == scalar.FRAME+scalar.CALLER, "wrong joint frame")
    scalar.check_call(batch, start, base)
    proof = Dispatch(scalar.decode(raw, base), base)
    proof.explore(0)
    check(all(proof.feasible_paths[0, h] for h in scalar.HEADS), "unreachable scalar header")
    selector(proof.effects)
    result = dict(kind=kind, entry=start, image_sha256=sha256(linked.data).hexdigest(),
                  batch_sha256=sha256(batch).hexdigest(), scalar_sha256=sha256(raw).hexdigest(),
                  scalar_entry=base, sample_bytes=257, comparisons=256, sample_at=1024,
                  mixed_at=96, sample_words=577, entry_paths=sum(proof.paths.values()),
                  solver=z.get_version_string())
    if mutations:
        result["mutations"] = controls(proof)
    return result


def observe(op, *args):
    """Evaluate the original symbolic expression and independent term checker."""
    if op == "threshold":
        value = mem.evaluate(MIXED, [(scalar.N, mem.const(args[0])), (SAMPLE, mem.const(args[1]))])
        check(z.is_true(value) or z.is_false(value), "undecided selector")
        return z.is_true(value)
    if op == "sum":
        kinds = [mem.fresh(8) for _ in range(257)]
        terms = [z.If(a == b, mem.const(0), mem.const(1)) for a, b in zip(kinds, kinds[1:])]
        return paths.selector(sum(terms[i] for i in args[0]), kinds)
    raise ValueError("unknown selector control")


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        if __package__:
            from .vector_control import exercise
        else:
            from vector_control import exercise
        print(exercise("selector", observe))
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=scalar.vector_entry.PINS, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
