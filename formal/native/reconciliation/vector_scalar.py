#!/usr/bin/env python3
"""Inductive access and return check for the grouped scalar suffix (_mk_fn7).

The contract at BL comes from vector_commit. The caller supplies the 16-byte
aligned SP, writable 640 bytes below it and its original 448-byte frame.
Assume disjoint nonwrapping input columns of the indicated lengths on valid
shapes, ordinary little-endian memory, and no concurrent interference.
Pointers and entry registers are symbolic. Contents may vary on each read.

Decode the whole function, including modulo paths. At every edge entering
one of those paths prove the condition false. Check every remaining word
from entry or an inductive loop cut. SIMD arithmetic produces arbitrary
values after checking its sources. Both selector outcomes must be safe.
This proves progress, access bounds, preservation, publication extent and
return ranges. Arithmetic equivalence of the ledger is a separate question.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

import capstone as cs
import z3 as z

if __package__:
    from . import driver, isa_memory as mem, vector_entry
else:
    import driver
    import isa_memory as mem
    import vector_entry

check, const = mem.check, mem.const
BASE, ROW, N = mem.STACK, mem.INDEX, mem.N
FRAME, CALLER, LEDGER = 640, 448, 176
HEADS = (91, 957, 1012)
REDUNDANT = {73, 75, 77, 79, 81, 84, 935, 937, 939, 941, 943, 946}
POINTERS = (448, 456, 464, 472, 432, 408, 400, 440)
READS = {pc: j for path in ((92, 93, 95, 96, 98, 143, 147, 99),
                          (966, 959, 958, 961, 970, 972, 973, 974),
                          (1013, 1016, 1015, 1020, 1018, 1041, 1042, 1022))
         for j, pc in enumerate(path)}
SELECTOR = (350, 351, 353, 385, 386, 437, 459, 505, 527, 573, 595,
            641, 667, 721, 760, 815, 818)
CONDITIONAL = {"b.eq", "b.ne", "b.hs", "b.hi", "b.lo", "cbz", "cbnz", "tbz", "tbnz"}


def decode(raw, base):
    decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = list(decoder.disasm(raw, base))
    check(len(raw) == 1527*4 and len(code) == 1527 and base % 4 == 0, "scalar extent")
    return code


def graph(code, base):
    """Targets first, then fallthrough. RET has its own symbolic check."""
    edges = {}
    for pc, ins in enumerate(code):
        check(ins.address == base+4*pc and ins.size == 4, "scalar instruction position")
        op = ins.mnemonic
        dst = []
        if op == "b" or op in CONDITIONAL:
            target = ins.operands[-1]
            check(target.type == cs.arm64.ARM64_OP_IMM and target.imm % 4 == 0,
                  "nonliteral branch")
            dst.append((target.imm-base)//4)
        if op not in ("ret", "b"):
            dst.append(pc+1)
        check(all(0 <= i < len(code) for i in dst), "scalar branch outside function")
        edges[pc] = dst
    return edges


def reachable(edges, prune):
    todo, seen = [0], set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        todo.extend(edges[pc][1:] if pc in prune else edges[pc])
    return seen


def interface():
    """The private ledger, kind descriptor and last four pointer/length pairs."""
    s = mem.State(dict(mem.SAVED, sp=BASE, x0=BASE+LEDGER, x1=BASE+160), {}, ())
    for j, (ptr, size) in enumerate(zip(mem.COLS, mem.LENGTHS, strict=True)):
        if j in (1, 2, 3):
            s.regs[f"x{2*j}"], s.regs[f"x{2*j+1}"] = ptr, size
        else:
            at = 160 if j == 0 else (j-4)*16
            s.write(at, ptr)
            s.write(at+8, size)
    for at in range(LEDGER, LEDGER+96, 8):
        s.write(at, mem.fresh())
    return s


def cut(head):
    """Arbitrary live scalar values, exact pointers, cursor and saved registers."""
    check(head in HEADS, "unknown suffix loop")
    s = mem.State(dict(sp=BASE-FRAME, x18=mem.SAVED["x18"], x27=BASE+LEDGER,
                       x22=N, x0=ROW), {}, (mem.VALID, z.ULT(ROW, N)))
    for i, name in enumerate(mem.SAVE_ORDER):
        s.write(-160+8*i, z.Extract(63, 0, mem.SAVED[name]))
    for at, ptr in zip(POINTERS, mem.COLS, strict=True):
        s.write(at-FRAME, ptr)
    registers = (2, 4, 6, 21, 23, 24, 25, 26, 30) if head == 91 else (14, 17, 19, 20, 21, 24, 26, 28)
    for i in registers:
        s.regs[f"x{i}"] = mem.fresh()
    for at in (336, 344, 392, *((248, 256, 272, 288, 304, 416) if head != 91 else ())):
        s.write(at-FRAME, mem.fresh())
    if head == 957:
        s.regs["x3"] = const(1)
    return s


def spans():
    """Use 65-bit byte bounds so a one-past address may equal 2^64."""
    base, i, b = z.BitVecs("origin index byte", 64)
    wide = lambda v: z.ZeroExt(1, v)

    def prove(premises, claim):
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=30000)
        solver.add(*premises)
        check(solver.check() == z.sat, "empty suffix range")
        solver.add(z.Not(claim))
        check(solver.check() == z.unsat, "suffix address wrap or alignment")

    prove((z.UGE(base, FRAME), z.ULE(wide(base)+CALLER, 1 << 64),
           base & 15 == 0, z.ULT(i, FRAME+CALLER)),
          z.And(wide(base-FRAME+i) == wide(base)-FRAME+wide(i),
                (base-FRAME) & 15 == 0, (base-160) & 15 == 0))
    for width in (1, 8):
        end = wide(base)+wide(N)*width
        prove((z.ULE(N, 65535), z.ULT(i, N), z.ULT(b, width),
               z.ULE(end, 1 << 64), base & (width-1) == 0),
              z.And(wide(base+i*width+b) == wide(base)+wide(i)*width+wide(b),
                    z.ULT(wide(base+i*width+b), end), (base+i*width) & (width-1) == 0))


class Suffix(mem.Analysis):
    def __init__(self, code, base):
        super().__init__(code)
        self.base = base
        self.edges = graph(code, base)
        self.effects = {}
        self.excluded = set()

    def edge(self, s, root, head):
        check((root == 0 or root == head) and not s.written, "invalid scalar loop transfer")
        incoming = cut(head)
        for key, expected in incoming.regs.items():
            check(key in s.regs, "missing loop register " + key)
            if key in {"sp", "x18", "x22", "x27", "x3"}:
                self.prove(s, s.regs[key] == expected, "lost loop register " + key)
            elif key != "x0":
                mem.scalar(s.regs[key])
        for at in range(-FRAME, 0, 8):
            if at not in incoming.memory:
                continue
            word = s.read(at, 8)
            if at >= -160 or at+FRAME in POINTERS:
                self.prove(s, word == incoming.read(at, 8), "wrong saved slot or pointer")
            else:
                mem.scalar(word)
        i = s.regs["x0"]
        progress = (i == 0) if not root else z.And(i == ROW+1, z.UGT(i, ROW))
        self.prove(s, z.And(mem.VALID, z.ULT(i, N), progress), "scalar loop bounds or progress")
        self.feasible_paths[root, head] += int(mem.feasible(s))
        self.paths[root, head] += 1

    def finish(self, s, root, target):
        for key, value in mem.SAVED.items():
            self.prove(s, z.Extract(63, 0, s.regs[key]) == z.Extract(63, 0, value),
                       "callee save " + key)
        self.prove(s, z.And(s.regs["sp"] == BASE, target == mem.SAVED["x30"]), "wrong scalar return")
        count, status = s.regs["x0"], s.regs["x1"]
        mem.scalar(count)
        mem.scalar(status)
        check(s.written in (0, 96), "partial scalar publication")
        if s.written:
            result = z.And(mem.VALID, z.ULE(count, N), z.ULE(status, 6), (status == 0) == (count == N))
        else:
            result = z.And(z.Not(mem.VALID), count == 0, status == 7)
        self.prove(s, result, "scalar publication or return range")
        self.paths[root, -1] += 1
        self.feasible_paths[root, -1] += int(mem.feasible(s))

    def transfer(self, s, op, values, bottom):
        pc = self.pc
        if pc in READS or pc in SELECTOR:
            check(len(op.memory) == 1 and not op.memory[0].write, "column load expected")
        for item in op.memory:
            address, size = mem.evaluate(item.address, values), item.size
            if pc in READS:
                j = READS[pc]
                width = mem.STRIDE[j]
                expected = mem.COLS[j] + (ROW << (3 if width == 8 else 0))
                check(size == width and mem.offset(address, expected) == 0, f"wrong indexed load at {pc}")
                self.prove(s, z.And(mem.VALID, z.ULT(ROW, mem.LENGTHS[j])), "row outside column")
                self.accesses.add((pc, "row", j, size))
                values.append((item.value, mem.fresh(8*size)))
            elif pc in SELECTOR:
                k = SELECTOR.index(pc)
                at = 0 if not k else 1+16*(k-1)
                check(size == (16 if k else 1) and mem.offset(address, mem.COLS[0]) == at,
                      f"wrong selector load at {pc}")
                self.prove(s, z.And(mem.VALID, z.UGE(N, at+size)), "selector beyond suffix")
                self.accesses.add((pc, "selector", at, size))
                values.append((item.value, mem.fresh(8*size)))
            else:
                at = mem.offset(address, BASE)
                check(at is not None and at % size == 0, f"unrecognized scalar address at {pc}")
                local = bottom <= at and at+size <= 0
                header = 0 <= at and at+size <= 64 or 160 <= at and at+size <= LEDGER
                output = LEDGER <= at and at+size <= LEDGER+96
                check(local or header or output, f"outside scalar frame at {pc}")
                self.accesses.add((pc, "store" if item.write else "load", at, size))
                if item.write:
                    word = mem.evaluate(item.value, values)
                    if output:
                        check(at == LEDGER+s.written and size == 8, "nonsequential scalar publication")
                        mem.scalar(word)
                        s.written += 8
                    else:
                        check(local and (at+size <= -160 or pc < 10), "write to caller or saved state")
                    s.write(at, word)
                else:
                    check(not (output and s.written), "read after scalar publication")
                    values.append((item.value, s.read(at, size)))

    def step(self, s, op):
        check(op.inputs.keys() <= s.regs.keys(), f"uninitialized registers at {self.pc} "
              f"{op.inputs.keys() - s.regs.keys()}")
        check("x18" not in op.changes, "reserved register write")
        env = [(v, s.regs[key]) for key, v in op.inputs.items()]
        old = mem.offset(s.regs["sp"], BASE)
        new = mem.offset(mem.evaluate(op.changes["sp"], env), BASE) if "sp" in op.changes else old
        expected = -160 if self.pc < 10 or 1511 <= self.pc < 1521 else (
            0 if 1521 <= self.pc <= 1522 else -FRAME)
        check(new == expected, f"wrong scalar frame at {self.pc}")
        self.transfer(s, op, env, min(old, new))
        for key, value in op.changes.items():
            if key == "pc":
                continue
            if key.startswith("q") and not op.memory:
                for _, source in env:
                    mem.scalar(source)
                s.regs[key] = mem.fresh(128)
            else:
                s.regs[key] = mem.evaluate(value, env)
        for i in range(old, new):
            s.memory.pop(i, None)
        return env

    def initial(self, root):
        return interface() if root == 0 else cut(root)

    def explore(self, root):
        todo = [(root, self.initial(root), frozenset())]
        while todo:
            pc, s, history = todo.pop()
            self.pc = pc
            if history and pc in HEADS:
                self.edge(s, root, pc)
                continue
            check(pc not in history, "uncut scalar cycle")
            self.visited.add(pc)
            if pc not in self.effects:
                self.effects[pc] = mem.Effects(self.code[pc])
            op = self.effects[pc]
            env = self.step(s, op)
            next_pc = op.changes["pc"]
            if op.ins.mnemonic == "ret":
                self.finish(s, root, mem.evaluate(next_pc, env))
                continue
            destinations = self.edges[pc]
            check(len(destinations) == 1+int(op.conditional), "branch arity")
            if not op.conditional:
                check(mem.offset(next_pc, const(self.base)) == 4*destinations[0], "step target")
                todo.append((destinations[0], s, history | {pc}))
                continue
            check(z.is_app_of(next_pc, z.Z3_OP_ITE), "missing branch condition")
            cond = mem.evaluate(next_pc.arg(0), env)
            mem.scalar(cond)
            for j, dst in enumerate(destinations):
                check(mem.offset(next_pc.arg(j+1), const(self.base)) == 4*dst, "branch target")
            if pc == 28:
                self.prove(s, cond == z.Not(mem.VALID), "suffix shape check")
                cond = z.Not(mem.VALID)
            if pc in REDUNDANT:
                self.prove(s, z.Not(cond), "reachable modulo path")
                self.excluded.add(pc)
            else:
                todo.append((destinations[0], s.fork(cond), history | {pc}))
            todo.append((destinations[1], s.fork(z.Not(cond)), history | {pc}))

    def run(self):
        check(reachable(self.edges, set()) == set(range(1527)), "incomplete scalar CFG")
        for root in (0, *HEADS):
            self.explore(root)
        check(self.excluded == REDUNDANT and self.visited == reachable(self.edges, self.excluded)
              and len(self.visited) == 1055, "incomplete scalar coverage")
        for head in HEADS:
            check(self.feasible_paths[0, head] and self.feasible_paths[head, head] and self.feasible_paths[head, -1],
                  "missing initial, induction or exit case")
        return dict(words=len(self.code), checked=len(self.visited), unreachable=len(self.code)-len(self.visited),
                    guards=sorted(self.excluded),
                    feasible_paths={f"{a}->{b}": n for (a,b), n in self.feasible_paths.items()},
                    obligations=self.obligations, queries=self.queries, accesses=len(self.accesses),
                    paths={f"{a}->{b}": n for (a,b), n in self.paths.items()})


# Changes are made after link pinning. Each mutant must reach the changed
# instruction and fail at the intended semantic obligation.
MUTATIONS = (
    (0, 0, 0x6db63bef, 0x6db73bef, "wrong scalar frame"),
    (0, 13, 0xf9415ff6, 0xf94157f6, "suffix shape check"),
    (0, 28, 0x54000521, 0x54000520, "suffix shape check"),
    (0, 73, 0x54000ba8, 0x54000ba2, "reachable modulo path"),
    (0, 818, 0x3ccf1125, 0x3ccf2125, "wrong selector load"),
    (91, 88, 0x91000400, 0x91000800, "scalar loop bounds or progress"),
    (91, 92, 0x38606908, 0x38606928, "wrong indexed load"),
    (91, 93, 0xf860792c, 0xf860692c, "wrong indexed load"),
    (91, 95, 0xf860794e, 0xf876794e, "wrong indexed load"),
    (957, 1005, 0x91000400, 0x91000000, "scalar loop bounds or progress"),
    (1012, 1011, 0x54001d00, 0x54001d01, "scalar loop bounds or progress"),
    (91, 1280, 0x528000a1, 0x52800001, "scalar publication or return range"),
    (957, 1282, 0xaa1803f9, 0xaa1203f9, "private state in scalar"),
    (91, 1504, 0xa9002b69, 0xa9012b69, "nonsequential scalar publication"),
    (957, 1507, 0xa902fb64, 0xa902fb72, "private state in scalar"),
    (957, 1512, 0xa9497bfd, 0xa9487bfd, "callee save x29"),
    (957, 1521, 0x6cca3bef, 0x6cc93bef, "wrong scalar frame"),
)


def check_call(batch, start, target):
    op, = mem.decode(batch[411*4:412*4], start+411*4)
    check(op.ins.mnemonic == "bl" and op.changes["pc"].as_long() == target and
          op.changes["x30"].as_long() == start+412*4, "scalar call or return address")


def controls(proof, batch, start):
    results = {}
    changed = bytearray(batch)
    changed[411*4] ^= 1
    try:
        check_call(changed, start, proof.base)
    except ValueError as e:
        check(str(e) == "scalar call or return address", "unexpected BL rejection")
        results["batch.411"] = str(e)
    else:
        raise ValueError("accepted scalar call mutation")

    for root, pc, old, new, reason in MUTATIONS:
        code = proof.code.copy()
        check(bytes(code[pc].bytes) == struct.pack("<I", old), "stale scalar control")
        replacement, = mem.decode(struct.pack("<I", new), proof.base+4*pc)
        code[pc] = replacement.ins
        trial = Suffix(code, proof.base)
        # Share only the decoded effects of unchanged words. Path states,
        # branch targets, proof obligations and solver queries are fresh.
        trial.effects = {k: v for k, v in proof.effects.items() if k != pc}
        try:
            trial.explore(root)
        except ValueError as e:
            check(pc in trial.visited and reason in str(e) and "unknown" not in str(e),
                  f"unexpected failure of word {pc}: {e}")
            results[str(pc)] = str(e)
        else:
            raise ValueError(f"accepted scalar mutation at {pc}")
    return results


def audit(image: Path, kind: str, *, mutations=False):
    linked, start, batch, depth = vector_entry.load_image(image, kind)
    base, raw = driver.unique(linked, "_mk_fn7")
    check(depth == FRAME+CALLER, "wrong joint frame")
    check_call(batch, start, base)
    spans()
    proof = Suffix(decode(raw, base), base)
    result = proof.run()
    result.update(kind=kind, image_sha256=sha256(linked.data).hexdigest(), entry=start,
                  batch_sha256=sha256(batch).hexdigest(), scalar_sha256=sha256(raw).hexdigest(),
                  scalar_entry=base, return_address=start+412*4, frame=FRAME, joint_frame=depth,
                  headers=list(HEADS), solver=z.get_version_string(), capstone=cs.__version__)
    if mutations:
        result["mutations"] = controls(proof, batch, start)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=vector_entry.PINS, required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
