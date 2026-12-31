#!/usr/bin/env python3
"""Inductive access check over independently decoded A64 effects.

Explore branches from the function entry and three loop invariants. At
each incoming edge prove the next invariant, including live register and
stack locations. Dead state has no readable value. All addresses are
symbolic, with nonwrapping disjoint stack and input regions as in the ABI.
Input elements are separate unconstrained values on every read. Decisions
about user data can take either edge. No sample or row bound is unrolled.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import struct
from pathlib import Path

import capstone
import z3 as z

if __package__:
    from .isa_crosscheck_spec import Effects, check, const
else:
    from isa_crosscheck_spec import Effects, check, const

BATCH = 0x449d0
DIGEST = "d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180"
HEADS = (84, 761, 805)
STACK = z.BitVec("entry_sp", 64)
INDEX = z.BitVec("row", 64)
LENGTHS = [z.BitVec(f"length_{i}", 64) for i in range(8)]
N = LENGTHS[0]
VALID = z.And(z.ULE(N, 65535), *(n == N for n in LENGTHS[1:]))
COLS = [z.BitVec(f"base_{i}", 64) for i in range(8)]
STRIDE = [1, 8, 8, 8, 8, 8, 8, 1]
SAVED = {f"x{i}": z.BitVec(f"saved_x{i}", 64) for i in range(18, 31)}
SAVED.update({f"q{i}": z.BitVec(f"saved_q{i}", 128) for i in range(8, 16)})
SAVE_ORDER = [*(f"q{i}" for i in range(15, 7, -1)),
              *(f"x{i}" for i in range(28, 18, -1)), "x29", "x30"]
LEDGER = 160
FRAME = 544


def fresh(bits=64):
    return z.FreshConst(z.BitVecSort(bits), "data")


def offset(address, base):
    delta = z.simplify(address - base)
    if z.is_bv_value(delta):
        return delta.as_signed_long()
    return None


def decode(raw, address):
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_ARM)
    decoder.detail = True
    code = [Effects(i) for i in decoder.disasm(raw, address)]
    check(len(code) * 4 == len(raw), "incomplete disassembly")
    return code


def evaluate(expr, subst):
    return z.simplify(z.substitute(expr, *subst)) if subst else z.simplify(expr)


def scalar(value):
    """Only row/length metadata and payloads are public scalar sources.

    In particular no saved register, frame or column address may reach
    the control predicates, return values or ledger via a loop spill.
    """
    todo, seen = [value], set()
    while todo:
        term = todo.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if term.decl().kind() == z.Z3_OP_UNINTERPRETED:
            name = term.decl().name()
            check(name == "row" or name.startswith(("data!", "length_")),
                  "private state in scalar " + name)
        todo.extend(term.children())


def feasible(state):
    """Distinguish feasible paths in the access model from syntactic coverage.

    This is local to the entry or cut and its abstract payloads. A model
    satisfying these assumptions need not describe a full concrete run.
    """
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=30000)
    solver.add(*state.facts)
    result = solver.check()
    check(result in (z.sat, z.unsat), "undecided path feasibility")
    return result == z.sat


@dataclass
class State:
    regs: dict
    memory: dict
    facts: tuple
    written: int = 0

    def fork(self, fact):
        return State(self.regs.copy(), self.memory.copy(), self.facts + (fact,), self.written)

    def read(self, at, size):
        check(all(i in self.memory for i in range(at, at + size)), f"uninitialized byte at {at}")
        cells = [self.memory[i] for i in range(at, at + size)]
        first = cells[0][0]
        if first.size() == size*8 and all(v is first and k == j for j, (v,k) in enumerate(cells)):
            return first
        lanes = [z.Extract(k*8+7, k*8, v) for v,k in cells]
        return z.simplify(z.Concat(*reversed(lanes))) if size > 1 else lanes[0]

    def write(self, at, data):
        for k in range(data.size() // 8):
            self.memory[at+k] = (data, k)


def interface():
    # The adapter's stacked argument is at entry SP. The descriptor array
    # starts 16 bytes above SP and the caller's 96-byte ledger at +160.
    s = State(dict(SAVED, sp=STACK, x0=STACK+LEDGER), {}, ())
    for j in range(8):
        start = 16 + 16*j
        if j < 7:
            s.regs[f"x{j+1}"] = STACK + start
        else:
            s.write(0, STACK + start)
        s.write(start, COLS[j])
        s.write(start+8, LENGTHS[j])
    for k in range(0, 96, 8):
        s.write(LEDGER+k, fresh())
    return s


def cut(head):
    s = interface()
    s.facts = (VALID, z.ULT(INDEX, N))
    s.regs = dict(sp=STACK-FRAME, x0=STACK+LEDGER, x18=SAVED["x18"], x19=N, x8=INDEX)
    for j, reg in enumerate((13, 20, 21, 22, 23, 24, 5, 7)):
        s.regs[f"x{reg}"] = COLS[j]
    for reg in (9, 10, 12, 14, 15, 27, 30, *((2, 3, 6) if head == 84 else (25, 26, 28))):
        s.regs[f"x{reg}"] = fresh()
    for k, name in enumerate(SAVE_ORDER):
        s.write(-160+8*k, z.Extract(63, 0, SAVED[name]))
    s.write(-184, COLS[0])
    for at in ((-176, -168) if head == 84 else (-224, -216, -208, -200, -192, -176, -168)):
        s.write(at, fresh())
    return s


class Analysis:
    def __init__(self, code):
        self.code = code
        self.visited = set()
        self.accesses = set()
        self.paths = Counter()
        self.feasible_paths = Counter()
        self.obligations = 0
        self.queries = 0

    def prove(self, state, claim, reason):
        self.obligations += 1
        if z.is_true(z.simplify(claim)):
            return
        self.queries += 1
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=15000)
        solver.add(*state.facts, z.Not(claim))
        verdict = solver.check()
        check(verdict == z.unsat, f"{reason} at word {self.pc} ({verdict})")

    def edge(self, s, root, head):
        check(not s.written and (root == 0 or root == head), "ledger write or wrong loop on backedge")
        expected = cut(head)
        for key, value in expected.regs.items():
            check(key in s.regs, "missing live register " + key)
            if key in {"sp", "x0", "x18", "x19", "x13", "x20", "x21", "x22", "x23", "x24", "x5", "x7"}:
                self.prove(s, s.regs[key] == value, "lost loop register " + key)
            else:
                scalar(s.regs[key])
        for at in expected.memory:
            check(at in s.memory, f"uninitialized loop slot {at}")
            if -160 <= at < LEDGER or -184 <= at < -176:
                self.prove(s, s.read(at, 1) == expected.read(at, 1), "corrupt saved state")
            elif at % 8 == 0:
                scalar(s.read(at, 8))
        i = s.regs["x8"]
        progress = i == 0 if root == 0 else z.And(i == INDEX + 1, z.UGT(i, INDEX))
        self.prove(s, z.And(VALID, z.ULT(i, N), progress), "loop range or progress")
        check(feasible(s), "inconsistent loop entry or backedge")
        self.paths[root, head] += 1
        self.feasible_paths[root, head] += 1

    def finish(self, s, root, target):
        for key, expected in SAVED.items():
            self.prove(s, z.Extract(63, 0, s.regs[key]) == z.Extract(63, 0, expected),
                       "callee save " + key)
        self.prove(s, z.And(s.regs["sp"] == STACK, target == SAVED["x30"]), "return target or SP")
        scalar(s.regs["x0"])
        scalar(s.regs["x1"])
        self.prove(s, z.And(z.ULE(s.regs["x0"], N), z.ULE(s.regs["x1"], 7)), "return range")
        check(s.written in (0, 96), "partial ledger")
        guard = VALID if s.written else z.And(z.Not(VALID), s.regs["x0"] == 0, s.regs["x1"] == 7)
        self.prove(s, guard, "publication on wrong shape")
        self.paths[root, -1] += 1
        self.feasible_paths[root, -1] += int(feasible(s))

    def transfer(self, s, op, values, level):
        for access in op.memory:
            addr = evaluate(access.address, values)
            size = access.size
            at = offset(addr, STACK)
            if at is not None:
                check(at % size == 0 and level <= at and
                      (at+size <= 0 or 0 <= at and at+size <= 8 or
                       16 <= at and at+size <= 144 or LEDGER <= at and at+size <= LEDGER+96),
                      f"invalid frame access {at} at word {self.pc}")
                self.accesses.add((self.pc, "store" if access.write else "load", at, size))
                if access.write:
                    if at >= 0:
                        check(at == LEDGER + s.written and size == 8, "nonsequential ledger store")
                        scalar(evaluate(access.value, values))
                        s.written += size
                    s.write(at, evaluate(access.value, values))
                else:
                    values.append((access.value, s.read(at, size)))
                continue
            check(not access.write, "store outside private stack and ledger")
            for j, base in enumerate(COLS):
                displacement = offset(addr, base)
                indexed = offset(addr, base + (INDEX << (3 if STRIDE[j] == 8 else 0)))
                if displacement is None and indexed is None:
                    continue
                if indexed is not None:
                    check(indexed == 0 and size == STRIDE[j], "wrong indexed element")
                    self.prove(s, z.And(VALID, z.ULT(INDEX, LENGTHS[j])), "indexed bounds")
                    pos = "cursor"
                else:
                    check(j == 0 and 0 <= displacement and displacement+size <= 257,
                          "selector window")
                    self.prove(s, z.And(VALID, z.UGE(N, displacement+size)), "selector bounds")
                    pos = displacement
                self.accesses.add((self.pc, "column"+str(j), pos, size))
                values.append((access.value, fresh(size*8)))
                break
            else:
                raise ValueError(f"unrecognized address at word {self.pc}: {addr}")

    def step(self, s, op):
        check(op.inputs.keys() <= s.regs.keys(),
              f"dead state at word {self.pc}: {op.inputs.keys() - s.regs.keys()}")
        values = [(term, s.regs[key]) for key, term in op.inputs.items()]
        old = offset(s.regs["sp"], STACK)
        new = offset(evaluate(op.changes["sp"], values), STACK) if "sp" in op.changes else old
        check(new is not None and -FRAME <= new <= 0 and new % 16 == 0, "stack escape")
        self.transfer(s, op, values, min(old, new))
        for key, value in op.changes.items():
            if key != "pc":
                # Treat SIMD arithmetic results as arbitrary. Its entire
                # memory footprint and all sources still have to be safe.
                if key.startswith("q") and not op.memory:
                    for _, source in values:
                        scalar(source)
                    s.regs[key] = fresh(128)
                else:
                    s.regs[key] = evaluate(value, values)
        if new > old:
            for at in range(old, new):
                s.memory.pop(at, None)
        return values

    def explore(self, root):
        todo = [(root, interface() if root == 0 else cut(root), frozenset())]
        while todo:
            pc, s, history = todo.pop()
            if history and pc in HEADS:
                self.edge(s, root, pc)
                continue
            check(0 <= pc < len(self.code) and pc not in history, "unaccounted transfer or cycle")
            self.pc = pc
            self.visited.add(pc)
            op = self.code[pc]
            values = self.step(s, op)
            target = op.changes["pc"]
            if op.ins.mnemonic == "ret":
                self.finish(s, root, evaluate(target, values))
                continue
            edges = [(target, z.BoolVal(True))]
            if op.conditional:
                check(z.is_app_of(target, z.Z3_OP_ITE), "unknown branch")
                cond = evaluate(target.arg(0), values)
                scalar(cond)
                edges = [(target.arg(1), cond), (target.arg(2), z.Not(cond))]
            for edge, fact in edges:
                dst = offset(evaluate(edge, values), const(BATCH))
                check(dst is not None and dst % 4 == 0, "misaligned target")
                child = s.fork(fact) if op.conditional else s
                todo.append((dst//4, child, history | {pc}))

    def run(self):
        for root in (0, *HEADS):
            self.explore(root)
        check(self.visited == set(range(989)) and sum(self.paths.values()) == 60,
              "incomplete branch or instruction coverage")
        return dict(words=len(self.visited), paths={f"{a}->{b}": n for (a,b), n in self.paths.items()},
                    feasible_paths={f"{a}->{b}": n for (a,b), n in self.feasible_paths.items()},
                    obligations=self.obligations, unsat=self.queries, accesses=sorted(self.accesses))


def span_results():
    """Solve native SMT-LIB queries with an independent bit-vector solver."""
    from core_binding import run_checker
    queries = json.loads(run_checker("reconciliation/isa_checks", ["span-queries"], []))
    answers = []
    for script in queries:
        assertions = list(z.parse_smt2_string(script))
        solver = z.SolverFor("QF_BV")
        solver.set(timeout=30000)
        solver.add(*assertions[:-1])
        before = solver.check()
        solver.add(assertions[-1])
        answers.append([str(before), str(solver.check())])
    return answers


def checked_spans(results):
    from core_binding import encoded, run_checker
    return json.loads(run_checker("reconciliation/isa_checks", ["span-result"], [encoded(results)]))


class Reader:
    """Run native memory requests in order against the symbolic state."""

    def observe(self, command, *args):
        if command == "heads":
            return HEADS
        if command == "spans":
            return checked_spans(span_results())
        if command == "empty":
            self.state = State({}, {}, ())
        elif command == "write":
            self.state.write(args[0], const(*args[1:]))
        elif command == "read":
            return self.state.read(*args).as_long()
        elif command == "cut":
            self.state = cut(*args)
            self.analysis = Analysis([])
        elif command == "live":
            return args[0] in self.state.memory
        elif command == "step":
            pc, word = args
            self.analysis.pc = pc
            op, = decode(struct.pack("<I", word), BATCH + 4*pc)
            self.analysis.step(self.state, op)
        elif command == "edge":
            head, phase = args
            state = cut(head)
            analysis = Analysis([])
            analysis.pc = head
            if phase >= 1:
                state.regs["x8"] += 1
            if phase == 2:
                state = state.fork(state.regs["x8"] != N)
            analysis.edge(state, head, head)
        elif command == "backedge":
            self.analysis.pc = args[0]
            self.analysis.edge(self.state, args[0], args[0])
        elif command == "spill":
            self.state.write(args[0], SAVED[args[1]])
        elif command == "drop":
            del self.state.regs[args[0]]
        elif command == "at_end":
            self.state = self.state.fork(INDEX == N)
        elif command == "minimum":
            self.state = self.state.fork(z.UGE(N, args[0]))
        elif command == "invalid_shape":
            self.state = interface().fork(z.Not(VALID))
            self.analysis = Analysis([])
        elif command == "finish":
            self.analysis.pc, x0, x1, self.state.written = args
            self.state.regs.update(x0=const(x0), x1=const(x1))
            self.analysis.finish(self.state, 0, SAVED["x30"])
        else:
            raise ValueError("unknown memory request")


def audit(image):
    with image.open("rb") as stream:
        stream.seek(BATCH)
        raw = stream.read(989*4)
    check(sha256(raw).hexdigest() == DIGEST, "batch digest mismatch")
    return Analysis(decode(raw, BATCH)).run()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
