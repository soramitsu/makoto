"""Replay paired direct C evaluations and check their logical and live library effects."""

import argparse
from collections import Counter
import copy
import itertools
import json
from pathlib import Path

import arena_capture
from local_c_eval import Execution
from local_c_memory import Memory, PRIVATE, Streams, pack
import local_c_streams
import local_c_trees
from retry_c import require
import table_cases_c


def compare(before, after):
    for i, (a, b) in enumerate(itertools.zip_longest(before, after), 1):
        if a != b:
            raise ValueError(f"evaluation {i} changed from {str(a)[:120]} to {str(b)[:120]}")


def pair(history, trees, commands, live, reverse, reuse):
    plain, observed = trees
    replies, operations, counts = live
    left = Execution(plain, plain, commands, reverse=reverse, reuse=reuse)
    right = Execution(observed, plain, commands, reverse=reverse, reuse=reuse)
    original = left.run()
    require(not left.probes, "a baseline evaluation was erased")
    files = right.run()
    compare(left.events, right.events)
    require(left.memory.objects == {p: v for p, v in right.memory.objects.items() if p < PRIVATE},
            "final object bytes or initialization masks differ")
    require(left.memory.slots == {p: v for p, v in right.memory.slots.items() if p < PRIVATE},
            "pointer identities differ in final objects")
    require(original == {k: files[k] for k in ("stdout", "stderr")}, "changed original output")
    require(original["stdout"] == replies, "replies differ from live executions")
    compare(operations, [(op, dest) for op, dest, _ in right.streams.calls])
    require(local_c_streams.check(history, files, right.streams.calls) == counts,
            "interpreted streams disagree with live coverage")
    events = Counter(e[0] for e in left.events)
    require(events["update-read"] == events["update-write"] > 0, "lost update")
    require(right.memory.stats["overlaps"] and right.memory.stats["one_past"]
            and bool(right.memory.stats["reuses"]) == reuse, "missing alias cases")
    require(sum(right.extra_reads.values()) == right.memory.stats["added_reads"],
            "unclassified observer read of original storage")
    return dict(reverse=reverse, reuse=reuse, public=len(left.events), events=events,
                added_loads=right.extra_reads,
                extra=right.probes, memory=right.memory.stats, displaced=right.relocated)


def controls(plain, observed, commands):
    """Require failures even for differences which leave all five files unchanged."""
    total = 0

    def reject(message, operation):
        nonlocal total
        try:
            operation()
        except ValueError as err:
            require(message in str(err), f"unexpected rejection {err}")
            total += 1
        else:
            raise ValueError(f"accepted control for {message}")

    m = Memory(lambda *_: None, False)
    p = m.new("a", 8, False, initial=b"abcdefgh")
    q = m.new("b", 8, True)
    m.write(q+1, m.read(p+1, 3, True, "load"), True, "store")
    reject("indeterminate", lambda: m.read(q, 2, True, "load"))
    reject("cross-domain", lambda: m.write(p+1, b"b", True, "store"))
    reject("depends", lambda: m.read(q+1, 1, False, "load"))
    reject("misaligned", lambda: m.read(p+1, 4, True, "load", "int"))
    reject("out of bounds", lambda: m.read(p+8, 1, True, "load"))
    reject("out of bounds", lambda: m.plus(p+1, 8))
    reject("overlapping", lambda: m.library("memcpy", [p+2, p, 6], False))
    reject("lifetime", lambda: m.end(p, True))
    reject("unexpected observer", lambda: m.library("free", [p], True))
    require(m.library("memcmp", [p, p, 8], False) == 0, "self-comparison")
    m.library("memmove", [p, p+8, 0], False)
    m.library("memmove", [p+2, p, 6], False)
    require(m.read(p, 8, False, "load") == b"ababcdef", "lost snapshot on forward overlap")
    m.library("memmove", [p, p+2, 6], False)
    require(m.read(p, 8, False, "load") == b"abcdefef", "lost snapshot on reverse overlap")
    io = Streams(m, "5")
    reject("unterminated", lambda: io.string(p, True))
    reject("consumed input", lambda: io.call("scanf", [b"%zu", p], True))
    reject("original stream", lambda: io.call("output_fputc", [65, 2], True))
    reject("unsupported format", lambda: io.call("output_fprintf", [2, b"%n", p], False))
    m.end(p, False)
    reject("lifetime", lambda: m.read(p, 1, True, "load"))
    a, b = ("load", p, b"a"), ("load", p+1, b"a")
    for changed in ([a], [b, a], [a, a], [a, b, b], [a, ("load", p+1, b"b")]):
        reject("evaluation", lambda: compare([a, b], changed))
    # A pointer embedded in a copied record must keep the old identity.
    # Reuse the exact same address and leave its numeric bytes untouched.
    reuse = Memory(lambda *_: None, True)
    old = reuse.library("calloc", [1, 8], False)
    record = reuse.new("record", 24, False, initial=bytes(24))
    reuse.write(record, pack(old, "void *"), False, "store")
    reuse.library("memmove", [record+8, record, 16], False)
    require(reuse.read(record+8, 8, True, "load", "void *") == old, "lost copied pointer")
    reuse.library("free", [old], False)
    new = reuse.library("calloc", [1, 8], False)
    require(new == old and new.generation != old.generation, "missing address reuse")
    reject("identity", lambda: reuse.read(record+8, 8, True, "load", "void *"))
    reject("identity", lambda: reuse.read(old, 1, True, "load"))
    reject("identity", lambda: reuse.library("free", [old], False))
    reuse.write(record, pack(new, "void *"), False, "store")
    reuse.write(record, pack(new, "void *")[:1], False, "store")
    reject("identity", lambda: reuse.read(record, 8, False, "load", "void *"))
    reuse.library("free", [new], False)

    # Change actual tree fragments after the independent syntax check.
    # A second load of the same value, or a change of prefix to postfix,
    # can preserve every output file. Neither can preserve evaluation.
    prefix = "1\n"+commands.splitlines()[1]+"\n"

    def prefix_run(modify=None):
        machine = Execution(observed, plain, prefix)
        if modify is not None:
            params, body = machine.functions["main"]
            body = copy.deepcopy(body)
            modify(body)
            machine.functions["main"] = params, body
        return machine.run(), machine.events

    def duplicate(body):
        count = next(n for n in local_c_trees.walk(body)
                     if n.get("castKind") == "LValueToRValue"
                     and n["inner"][0].get("referencedDecl", {}).get("name") == "count")
        body["inner"].insert(-1, count)

    def postfix(body):
        loop = next(n for n in body["inner"] if n["kind"] == "ForStmt")
        step = loop["inner"][3]
        require(step["opcode"] == "++" and not step["isPostfix"], "review row update")
        step["isPostfix"] = True

    reference, events = prefix_run()
    for modify in (duplicate, postfix):
        streams, changed = prefix_run(modify)
        require(streams == reference, "control changed output files")
        reject("evaluation", lambda: compare(events, changed))

    # A probe tries to store back a byte through the actual pointer operand
    # of lookup_read. Start a separate invocation before any file effects.
    def aliased_write():
        machine = Execution(observed, plain, prefix)
        params, body = machine.functions["lookup_read"]
        decl = body["inner"][0]
        read = next(n for n in local_c_trees.walk(decl) if n.get("opcode") == "*")
        store = dict(kind="BinaryOperator", type=read["type"], opcode="=",
                     inner=[read, dict(kind="IntegerLiteral", type=read["type"], value="7")])
        machine.functions["lookup_read"] = params, dict(body, inner=[decl, store])
        ptr = machine.memory.new("key", 1, False, initial=bytes([7]))
        machine.invoke("lookup_read", [0, ptr], True)

    reject("cross-domain", aliased_write)
    return total


def check(history, sanitize=False, *, reverse=False, reuse=False):
    rows, _ = arena_capture.inputs(history)
    commands = table_cases_c.inputs(rows)
    actual = []

    def execute(p, q):
        actual.append(local_c_streams.live(history, commands, p, q, sanitize))

    plain, observed, stats = local_c_trees.build(history, execute)
    live, = actual
    result = dict(trees=stats, live=live[2], operations=len(live[1]), sanitized=sanitize,
                  controls=controls(plain, observed, commands))
    result["paired"] = pair(history, (plain, observed), commands, live, reverse, reuse)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true", help="instrument both live binaries with ASan/UBSan")
    parser.add_argument("--reverse", action="store_true", help="evaluate call arguments right to left")
    parser.add_argument("--reuse", action="store_true", help="recycle freed simulated calloc addresses")
    args = parser.parse_args()
    print(json.dumps(check(args.history, args.sanitize, reverse=args.reverse, reuse=args.reuse),
                     indent=2, sort_keys=True))
