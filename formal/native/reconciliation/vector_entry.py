#!/usr/bin/env python3
"""Symbolic entry, rejection and publication for grouped record_batch.

Use little-endian ARM64 single-instruction effects from Capstone and the
independent bit-vector model. Assume ordinary accessible memory, no alias
between the private frame, stacked argument, descriptor records and ledger,
and no interference. The caller supplies a 16-byte aligned SP, eight
readable 16-byte descriptors, and a writable 96-byte ledger. Both object
types are 8-byte aligned. The Q transfers may use normal unaligned access.

The two continuations start at words 72 and 381. The publication proof
starts at 412 after the scalar call or at 414 on a complete vector result.
It requires the intervening code to maintain SP, x18, the saved slots and
output pointer and to provide the final private ledger and progress bounds.
No assumption about a column's contents or capacity is needed at entry.
"""
import argparse
import sys
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import z3 as z

if __package__:
    from . import arm, image_integrity as integrity, isa_memory as mem, path_evidence
    from .vector_step import entry72, path_cases, path_edits
else:
    import arm
    import image_integrity as integrity
    import isa_memory as mem
    import path_evidence
    from vector_step import entry72, path_cases, path_edits

check, const = mem.check, mem.const
PINS = {
    "chain": (0x1000449d0, "f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d"),
    "slices": (0x1000355b0, "22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814"),
}
FRAME = 448
SP = mem.STACK - FRAME
OUTPUT = z.BitVec("entry_output", 64)
DESCRIPTORS = [z.BitVec("entry_" + name, 64) for name in arm.NAMES]
TOTALS = [z.BitVec("initial_" + name, 64) for name in arm.FIELDS]
RESULT = [z.BitVec("result_" + name, 64) for name in arm.FIELDS]
SLOTS = {288 + 8*i: z.Extract(63, 0, mem.SAVED[name])
         for i, name in enumerate(mem.SAVE_ORDER)}
LENGTH_READS = (13, 16, 19, 22, 25, 28, 31, 35)
GUARDS = dict(zip((15, 18, 21, 24, 27, 30, 33, 37),
                  (z.UGT(mem.N, 65535), *(n != mem.N for n in mem.LENGTHS[1:])), strict=True))
COPIES = {38: 32, 40: 64, 42: 0, 416: 32, 418: 64, 420: 0}
WORDS = (*range(72), *range(412, 422))


def spans():
    """Lift the local byte bounds to non-wrapping addresses, including byte 2^64-1."""
    base, i = z.BitVecs("entry_base entry_byte", 64)
    wide = lambda x: z.ZeroExt(1, x)
    for label, size, align, below in (("stack", FRAME + 8, 16, FRAME),
                                      ("descriptor", 16, 8, 0), ("ledger", 96, 8, 0)):
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=15000)
        solver.add(z.UGE(base, below), z.ULE(wide(base) + size - below, 1 << 64),
                   base & (align-1) == 0, z.ULT(i, size))
        check(solver.check() == z.sat, "inconsistent " + label + " span")
        solver.add(z.Or(wide(base-below+i) != wide(base)-below+wide(i),
                        (base-below) & (align-1) != 0))
        check(solver.check() == z.unsat, "wrapping or misaligned " + label)


def decode(raw, base):
    check(len(raw) == 422*4, "wrong batch length")
    ops = mem.decode(raw[:72*4], base) + mem.decode(raw[412*4:], base+412*4)
    return dict(zip(WORDS, ops, strict=True))


def return_frame():
    """Only these preserved values may be needed to reject and return."""
    s = mem.State(dict(sp=SP, x18=mem.SAVED["x18"]), {}, ())
    for at, saved in SLOTS.items():
        s.write(at, saved)
    return s


class Entry(mem.Analysis):
    def __init__(self, code, base):
        super().__init__(code)
        self.base = base

    def step(self, s, pc, target=None):
        self.pc = pc
        self.visited.add(pc)
        op = self.code[pc]
        check(op.ins.address == self.base+4*pc, f"wrong fetch at word {pc}")
        check(op.inputs.keys() <= s.regs.keys(), f"undefined input at word {pc}")
        env = [(v, s.regs[k]) for k, v in op.inputs.items()]
        ev = lambda v: mem.evaluate(v, env)
        if pc in LENGTH_READS or pc == 34:
            check(len(op.memory) == 1, "missing descriptor access")
            item, = op.memory
            j = 7 if pc == 34 else LENGTH_READS.index(pc)
            address = mem.STACK if pc == 34 else DESCRIPTORS[j]+8
            check(not item.write and item.size == 8 and mem.offset(ev(item.address), address) == 0,
                  f"descriptor address at word {pc}")
            env.append((item.value, DESCRIPTORS[j] if pc == 34 else mem.LENGTHS[j]))
        elif pc in COPIES:
            check(len(op.memory) == 2, "missing ledger pair")
            for k, item in enumerate(op.memory):
                at = COPIES[pc] + 16*k
                check(item.write == (pc >= 416) and item.size == 16 and
                      mem.offset(ev(item.address), OUTPUT) == at, f"ledger address at word {pc}")
                fields = RESULT if item.write else TOTALS
                pair = z.Concat(fields[at//8+1], fields[at//8])
                if item.write:
                    self.prove(s, ev(item.value) == pair, "wrong published ledger")
                    s.written += 16
                else:
                    env.append((item.value, pair))
        else:
            for item in op.memory:
                at = mem.offset(ev(item.address), SP)
                check(at is not None and 0 <= at and at+item.size <= FRAME and
                      at % item.size == 0 and mem.offset(s.regs["sp"], SP) == 0,
                      f"private access at word {pc}")
                if item.write:
                    s.write(at, ev(item.value))
                else:
                    env.append((item.value, s.read(at, item.size)))
        for key, value in op.changes.items():
            if key != "pc":
                s.regs[key] = ev(value)
        self.prove(s, s.regs["sp"] == (mem.STACK if pc in (61, 62) else SP), "wrong frame")
        if target is None:
            target = const(self.base+4*(pc+1))
        self.prove(s, ev(op.changes["pc"]) == target, "wrong edge")

    def saved(self, s):
        self.prove(s, z.And(s.regs["sp"] == SP, s.regs["x18"] == mem.SAVED["x18"],
                           *(s.read(k, 8) == v for k, v in SLOTS.items())), "corrupt frame")

    def finish(self, s, count, error):
        for pc in range(51, 62):
            self.step(s, pc)
        self.step(s, 62, mem.SAVED["x30"])
        for name, original in mem.SAVED.items():
            self.prove(s, z.Extract(63, 0, s.regs[name]) == z.Extract(63, 0, original),
                       "restore " + name)
        self.prove(s, z.And(s.regs["x0"] == count, s.regs["x1"] == error), "wrong result")

    def reject(self):
        # Each rejection edge establishes return_frame. Starting with
        # only that frame leaves every scratch register and slot unreadable.
        s = return_frame()
        self.step(s, 49)
        self.step(s, 50)
        self.finish(s, 0, 7)
        check(s.written == 0, "published on rejection")

    def handoff(self, s, vector):
        self.saved(s)
        regs = s.regs
        self.prove(s, z.And(regs["x0"] == mem.N, regs["x16"] == DESCRIPTORS[7],
                           *(regs[f"x{i+1}"] == d for i, d in enumerate(DESCRIPTORS[:7])),
                           regs["x19"] == OUTPUT, regs["x22"] == 0, regs["x28"] == TOTALS[0],
                           *(s.read(176+8*i, 8) == t for i, t in enumerate(TOTALS))),
                   "wrong initial batch state")
        if vector:
            stack = {at: s.read(at, 8) for at in range(0, FRAME, 8)
                     if all(i in s.memory for i in range(at, at+8))}
            self.prove(s, entry72(regs, stack, DESCRIPTORS, TOTALS, mem.N, OUTPUT), "vector handoff")
        check(s.written == 0 and mem.feasible(s), "unreachable or published handoff")

    def enter(self):
        args = {f"x{i+1}": d for i, d in enumerate(DESCRIPTORS[:7])}
        s = mem.State(dict(mem.SAVED, sp=mem.STACK, x0=OUTPUT, **args), {}, ())
        for pc in range(38):
            if pc not in GUARDS:
                self.step(s, pc)
                continue
            failure = GUARDS[pc]
            self.step(s, pc, z.If(failure, const(self.base+4*49), const(self.base+4*(pc+1))))
            rejected = s.fork(failure)
            self.saved(rejected)
            self.prove(rejected, z.Not(mem.VALID), "rejected valid input")
            check(mem.feasible(rejected), f"unreachable rejection at word {pc}")
            s = s.fork(z.Not(failure))
        self.prove(s, mem.VALID, "missed invalid shape")
        for pc in range(38, 46):
            self.step(s, pc)
        large = z.UGE(mem.N, 256)
        self.step(s, 46, z.If(large, const(self.base+4*63), const(self.base+4*47)))
        short = s.fork(z.Not(large))
        self.step(short, 47)
        self.step(short, 48, const(self.base+4*381))
        self.handoff(short, False)
        vector = s.fork(large)
        for pc in range(63, 72):
            self.step(vector, pc)
        self.handoff(vector, True)

    def publish(self, scalar):
        # Scalar x0 counts only accepted rows after the vector prefix.
        # Preserve its status verbatim. Direct completion already has x0=N.
        s = return_frame()
        s.regs["x19"] = OUTPUT
        for i, value in enumerate(RESULT):
            s.write(176+8*i, value)
        if scalar:
            done, accepted, error = z.BitVecs("done accepted status", 64)
            s.regs.update(x0=accepted, x1=error, x22=done)
            s.facts = (mem.VALID, z.ULT(done, mem.N), z.ULE(accepted, mem.N - done))
            self.step(s, 412)
            self.step(s, 413, const(self.base+4*415))
            count = done + accepted
            self.prove(s, z.And(z.ULE(count, mem.N),
                               z.ZeroExt(1, count) == z.ZeroExt(1, done) + z.ZeroExt(1, accepted)),
                       "count overflow")
        else:
            count, error = mem.N, 0
            s.regs["x0"] = count
            s.facts = (mem.VALID,)
            self.step(s, 414)
        check(mem.feasible(s), "unreachable publication")
        for pc in range(415, 421):
            self.step(s, pc)
        self.step(s, 421, const(self.base+4*51))
        self.finish(s, count, error)
        check(s.written == 96, "incomplete ledger")

    def run(self):
        self.enter()
        self.reject()
        self.publish(False)
        self.publish(True)
        check(self.visited == set(WORDS), "incomplete entry or return coverage")
        return dict(words=len(WORDS), ranges=[[0, 71], [412, 421]], frame=FRAME,
                    obligations=self.obligations, unsat=self.queries, rejections=list(GUARDS),
                    handoffs={"381": [0, 255], "72": [256, 65535]}, returns=[49, 412, 414])


def controls(code, base):
    raw = bytearray(422*4)
    for pc, op in code.items():
        raw[pc*4:pc*4+4] = op.ins.bytes

    def replay(_, pc, word):
        altered = code.copy()
        altered[pc], = mem.decode(word, base+4*pc)
        proof = Entry(altered, base)
        try:
            if pc >= 412:
                proof.publish(pc < 414)
            elif 49 <= pc <= 62:
                proof.reject()
            else:
                proof.enter()
        except ValueError as exc:
            return pc in proof.visited, str(exc)
        return pc in proof.visited, None

    return path_edits("entry", raw, replay)


class EntryObserver:
    def __call__(self, raw, action, *args):
        if action == "link":
            spans()
            base, _ = PINS[args[0]]
            self.paths = {}

            class Trace(Entry):
                def handoff(proof, state, vector):
                    super().handoff(state, vector)
                    self.paths[vector] = z.And(*state.facts)

            self.proof = Trace(decode(raw, base), base)
            values = self.proof.run()
            return [values["words"], values["frame"], len(values["rejections"])]
        if action == "lengths":
            replacements = list(zip(mem.LENGTHS, map(const, args), strict=True))
            return [key for key, path in self.paths.items()
                    if z.is_true(mem.evaluate(path, replacements))]
        if action == "mutations":
            base, _ = PINS[args[0]]
            return len(controls(decode(raw, base), base))
        if action == "erase":
            state = return_frame()
            del state.memory[args[0]]
            return self.proof.step(state, args[1])
        if action == "damage":
            state = return_frame()
            state.write(args[0], const(args[1], 8))
            return self.proof.saved(state)
        if action == "short":
            return decode(raw[:-args[0]], 0)
        if action in ("large", "symlink"):
            with TemporaryDirectory() as tmp:
                file = Path(tmp) / "measure"
                if action == "symlink":
                    file.write_bytes(raw)
                    link = file.with_name("alias")
                    link.symlink_to(file)
                    file = link
                else:
                    file.write_bytes(bytes(args[1]))
                return audit(file, args[0])
        raise ValueError("unknown entry request")


def load_image(image: Path, kind: str):
    """Bind the entry and scalar checks to the same bounded image format and pins."""
    check(kind in PINS, "unknown driver")
    data = path_evidence.read_regular(image, 0x100000, "grouped image")
    with TemporaryDirectory(prefix="entry-") as tmp:
        path = Path(tmp) / "measure"
        path.write_bytes(data)
        linked = arm.Image(path)
    base, raw = arm.unique(linked, arm.SYMBOL)
    digest = sha256(raw).hexdigest()
    check((base, digest) == PINS[kind] and not any(base-8 < p < base+len(raw)
                                                  for p in linked.patches), "wrong grouped batch")
    depth = arm.grouped_frame(linked, raw)
    op, size, at, length = integrity.words(data, 2040, 4)
    check((op, size) == (29, 16) and at+length == len(data), "unexpected signature range")
    integrity.check_signature(data, at, executable_size=linked.text.size)
    return linked, base, raw, depth


def audit(image: Path, kind: str, *, mutations=False):
    linked, base, raw, depth = load_image(image, kind)
    spans()
    code = decode(raw, base)
    result = Entry(code, base).run()
    result.update(kind=kind, image_sha256=sha256(linked.data).hexdigest(), batch_sha256=sha256(raw).hexdigest(),
                  entry=base, frame_including_scalar=depth)
    if mutations:
        result["mutations"] = controls(code, base)
    return result


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        print(path_cases("entry", EntryObserver()))
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=PINS, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
