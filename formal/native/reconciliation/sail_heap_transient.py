"""Replay every allocator callback, vector and lbits guard of the first isolated Sail step.

As in sail_heap_epoch.py, --build is for a trusted local build only.
An archive is data and is never compiled or executed. Use --controls
with MAKOTO_TEST_TRANSIENT_RUN for archive mutations and, optionally,
MAKOTO_TEST_TRANSIENT_LEAN and MAKOTO_TEST_LEAN_BIN for kernel checks.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
from struct import iter_unpack, pack
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import sail_heap_epoch as epoch, heap_certificate as cert
else:
    import sail_heap_epoch as epoch
    import heap_certificate as cert

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import run_checker
sys.path.pop(0)

check, read, heap = epoch.check, epoch.read, epoch.heap


def instrument(work):
    """Anchor hooks in the private copy authenticated by epoch.prepare."""
    (work/"sail_heap_transient.h").write_bytes((heap.HERE/"sail_heap_transient.h").read_bytes())
    for name, hooks in {
        "sail_heap.c": (
            ("static void *remember(", '#include "sail_heap_transient.h"\nstatic void *remember('),
            ("    if (++live>peak) peak=live;",
             "    if (++live>peak) peak=live;\n"
             "    if (during_step) record_action(inside_resize?RESIZE_TO:CREATE_BLOCK,b,0,0,0,0);"),
            ("    live--;",
             "    if (during_step) record_action(inside_resize?RESIZE_FROM:DROP_BLOCK,&blocks[gap],0,0,0,0);\n"
             "    live--;"),
            ("    forget(ptr);\n    return remember(realloc(ptr,size),size,gmp);",
             "    inside_resize=true;\n    forget(ptr);\n"
             "    void *fresh=remember(realloc(ptr,size),size,gmp);\n"
             "    inside_resize=false;\n    return fresh;"),
            ("    indices++;", "    if (during_step) record_action(VECTOR_SLOT,b,len,width,index,0);\n    indices++;"),
            ("    headers++;", "    if (during_step) record_bits(ptr,init);\n    headers++;"),
        ),
        "sail_heap_epoch.c": (
            ("    observing = true;", "    begin_transient();\n    observing = true;"),
            ("    observing = false;", "    observing = false;\n    end_transient();"),
        ),
    }.items():
        src = (work/name).read_text()
        for old, new in hooks:
            check(src.count(old) == 1, "different first-step instrumentation anchor")
            src = src.replace(old, new)
        (work/name).write_text(src)


def capture(build, request, output, gmp=heap.GMP):
    epoch.capture(build, request, output, gmp, instrument=instrument)


# Pin the allocator and guard schedule independently of process addresses.
# Address equality, separation and reuse are checked against the live log.
INITIAL = (75501, 73016, 74075, 1059, 35, 6747, 176421)
FINAL = (76253, 73647, 74764, 1117, 98, 6932, 179253)
PRE = "3e13c71dd8560d970d6f5c21db8388db078b051c478032b367c4a5c389b71b6c"
POST = "578514a19094aa69ec560e05f0585f28ec0abe8f391edf9b8ef7649db737ef0b"
SCHEDULE = "dd6c76ae7773662cfcf384b87f1c44ec7b5ce8cdf967610fd521c41473f31fff"
EVENTS = 3890
CREATE, DROP, VECTOR, INIT, HEADER, RELEASE, CLAIM = range(7)


def guards(mode, *data):
    return run_checker("reconciliation/heap_guards", [mode], data)


def table(raw, counters, identity):
    guards("table", raw, pack("<7Q", *counters)+identity.encode())
    return {serial: (base, size, gmp)
            for serial, base, size, gmp in iter_unpack("<4Q", raw[56:])}


def include_registers(blocks, rows):
    for _, kind, _, serial, base, size, *_ in rows:
        if kind == 0:
            blocks[serial] = (base, size, 0)
        else:
            check(blocks.get(serial) == (base, size, int(kind == 3)),
                  "register reservation absent from allocator")


def replay(before, after, events, *, length=EVENTS, final=FINAL, expected=SCHEDULE, borrows=0):
    """Replay lifetimes for the full monitored allocation table, including untouched blocks."""
    active = before.copy()
    lives = {k: [*r, 0, len(events)+1] for k, r in active.items()}
    touched = set()
    high = INITIAL[0]
    schedule = sha256()
    in_place = 0
    stack = None
    opened = 0
    check(len(events) == length, "different trace length")
    for tick, (op, serial, base, size, gmp, a, b, c, d) in enumerate(events):
        check(op <= CLAIM and base and size and base+size < 2**64 and gmp <= 1,
              "bad operation or block")
        schedule.update(pack("<7Q", op, serial, size, gmp, a, b, c))
        touched.add(serial)
        if borrows and serial >= 2**32:
            # The longer probe records the open and close of the single
            # borrowed mpz_t slot as a separate reservation namespace.
            check(op in (CREATE, DROP, HEADER) and size == 16 and not gmp and base % 8 == 0,
                  "bad borrowed header")
            if op == CREATE:
                check(stack is None and serial == 2**32 + opened, "non-fresh borrow")
                stack = serial
                opened += 1
                lives[serial] = [base, size, gmp, tick+1, len(events)+1]
                active[serial] = (base, size, gmp)
            check(stack == serial, "inactive borrow")
            if op == DROP:
                stack = None
        elif op in (CREATE, CLAIM):
            high += 1
            check(serial == high, "non-fresh allocation")
            lives[serial] = [base, size, gmp, tick+1, len(events)+1]
            active[serial] = (base, size, gmp)
        check(active.get(serial) == (base, size, gmp), "stale or mismatched reservation")
        if op in (DROP, RELEASE):
            del active[serial]
            lives[serial][-1] = tick+1
        if op == RELEASE:
            check(tick+1 < len(events) and events[tick+1][0] == CLAIM
                  and events[tick+1][4] == gmp, "missing resize claim")
            in_place += events[tick+1][2] == base
        if op == CLAIM:
            check(tick and events[tick-1][0] == RELEASE, "missing resize release")
        if op == VECTOR:
            check(gmp == 0 and a*b == size and b and c < a and not d, "bad vector access")
        if op in (HEADER, INIT):
            check(gmp == 0 and size == 16 and base % 8 == 0, "bad header access")
        if op == HEADER:
            check(a < 2**31 and b < 2**32 and min(b, 2**32-b) <= a, "bad GMP magnitude")
            if a:
                check(d % 8 == 0 and active.get(c) == (d, a*8, 1), "stale or mismatched GMP limbs")
                touched.add(c)
            else:
                check(c == d == 0, "nonempty sentinel")
        elif op != VECTOR:
            check(a == b == c == d == 0, "unexpected event payload")
    check(stack is None and opened == borrows, "different borrowed intervals")
    check(active == after and high == final[0], "allocator result differs")
    # An address may host disjoint lifetimes. This profile also requires
    # non-overlap of the envelopes at distinct addresses.
    prior_base, limit, stop = 0, 0, 0
    for base, size, _, start, end in sorted(lives.values(), key=lambda r: (r[0], r[3])):
        check(stop <= start if prior_base == base else limit <= base, "overlapping live storage")
        prior_base, limit, stop = base, max(limit, base+size), end
    counts = Counter(e[0] for e in events)
    check(tuple(end-start for start, end in zip(INITIAL[2:], final[2:])) ==
          (counts[CREATE]-borrows, counts[DROP]-borrows, counts[CLAIM], counts[VECTOR], counts[INIT]+counts[HEADER]),
          "event counts differ")
    check(schedule.hexdigest() == expected, "different guard or allocation schedule")
    return lives, touched, dict(events=len(events), touched=len(touched), allocated=counts[CREATE]-borrows,
                                retired=counts[DROP]-borrows, resizes=counts[CLAIM], same_address=in_place,
                                vectors=counts[VECTOR], init=counts[INIT], headers=counts[HEADER],
                                transient=sum(bool(r[3]) and r[4] <= len(events) for r in lives.values()),
                                sentinel=sum(e[0] == HEADER and not e[5] for e in events))


def render(lives, touched, events, old, new, *, count=2810, namespace="HeapTransientData"):
    """Project the allocator log to touched IDs plus all register rows.
    The Lean checker verifies all auxiliary order and lifetime witnesses."""
    ids = sorted(touched | {r[3] for r in old+new})
    check(len(ids) == count, "different projected inventory")
    slots = {k: i for i, k in enumerate(ids)}
    order = sorted(ids, key=lambda k: (lives[k][0], lives[k][3]))
    ranks = {k: i for i, k in enumerate(order)}
    limits = Counter()
    for k in ids:
        base, size, *_ = lives[k]
        limits[base] = max(limits[base], base+size)
    entries = []
    for i, k in enumerate(ids):
        base, size, gmp, start, stop = lives[k]
        before = slots[old[i][3]] if i < len(old) else 0
        after = slots[new[i][3]] if i < len(new) else 0
        data = pack("<5Q6H", k, base, size, gmp, limits[base], start, stop, ranks[k],
                    slots[order[i]], before, after)
        entries.append(int.from_bytes(data, "little"))
    operations = []
    for e in events:
        extra = slots[e[7]] if e[0] == HEADER and e[5] else 0
        operations.append(int.from_bytes(pack("<9Q2H", *e, slots[e[1]], extra), "little"))
    return (f"import HeapTransient\nnamespace NiuePay.{namespace}\n"
            f"def trace : HeapTransient.History := ⟨{len(entries)},{len(operations)},{INITIAL[0]},\n"
            f"  (fun i => {cert.expression(entries, 416)}),\n"
            f"  (fun i => {cert.expression(operations, 608)})⟩\n"
            f"end NiuePay.{namespace}\n").encode()


def inspect(run, expected_heap, *, control=False):
    raw = read(run/"heap.bin", heap.MAX_HEAP, "invalid register snapshots")
    check(sha256(raw).hexdigest() == expected_heap, "different register snapshots")
    old, new = [rows for _, rows in cert.records(raw, 2)]
    blobs = [read(run/name, size, "bad "+name) for name, size in
             (("before.bin", 56+32*INITIAL[1]), ("after.bin", 56+32*FINAL[1]),
              ("transient.bin", 72*EVENTS))]
    before, after = table(blobs[0], INITIAL, PRE), table(blobs[1], FINAL, POST)
    include_registers(before, old)
    include_registers(after, new)
    check(len(blobs[2]) == 72*EVENTS, "bad event length")
    events = list(iter_unpack("<9Q", blobs[2]))
    lives, touched, report = replay(before, after, events)
    report.update(before_sha256=sha256(blobs[0]).hexdigest(), after_sha256=sha256(blobs[1]).hexdigest(),
                  trace_sha256=sha256(blobs[2]).hexdigest(), schedule_sha256=SCHEDULE)
    data = render(lives, touched, events, old, new)
    if control:
        counts = [report[name] for name in ("transient", "touched", "resizes", "vectors",
                                            "headers", "init", "sentinel")]
        observe("single", events, before, after, replay, counts, data)
    return data, report


PRINTS = {
    "HeapTransient": ("HeapTransient", "recorded indexed proper endpoints unique separate noWrap "
                      "disjoint current vector header sentinel limb expired unborn resize persistent"),
    "HeapTransientData": ("HeapTransientData", ""),
    "HeapTransientRun": ("HeapTransientRun", "checked bound throughout everyResize counterChange counterGap noReturn"),
}


def qualify(run, output, lean_bin):
    sources, prints, report = cert.proof_inputs(run/"heap.bin", samples=2, epoch=True)
    data, report["transient"] = inspect(run, report["heap_sha256"])
    for name in PRINTS:
        sources[name] = data if name == "HeapTransientData" else (heap.HERE/(name+".lean")).read_bytes()
    prints.update(PRINTS)
    report["scope"] = ("first isolated instruction, reported vector/lbits guards and allocator callbacks, "
                       "register reservations and touched allocation identities")
    return cert.check_sources(sources, prints, report, output, lean_bin)


def checked_kernel(profile, module):
    modules = os.environ.get("MAKOTO_TEST_"+profile+"_LEAN")
    tools = os.environ.get("MAKOTO_TEST_LEAN_BIN")
    if not modules or not tools:
        return
    tools = Path(tools).resolve()
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp, str(Path(modules).resolve()))),
                   PATH=str(tools)+os.pathsep+os.environ["PATH"])
        source = module+".lean"
        (Path(tmp)/source).write_bytes((heap.HERE/source).read_bytes())
        subprocess.run([tools/"lean", "-s65536", "-j1", "-DwarningAsError=true", "-o",
                        module+".olean", source], cwd=tmp, env=env, check=True)
        subprocess.run([tools/"leanchecker", module], cwd=tmp, env=env, check=True)


def observe(profile, events, before, after, observer, counts, data=b"", change_file=None):
    """Apply the native proposals to fresh lists and report the replay diagnostics."""
    raw = b"".join(pack("<9Q", *event) for event in events)
    plan = guards(profile+"-plan", raw).decode().splitlines()
    replies = [" ".join(map(str, counts))]
    for line in plan:
        action, *params = line.split()
        try:
            if action == "file":
                change_file(*params)
            else:
                changed = events.copy()
                arguments = list(map(int, params))
                if action == "copy":
                    pos, source = arguments
                    changed[pos] = events[source]
                elif action == "set":
                    pos, field, *words = arguments
                    row = changed[pos]
                    changed[pos] = row[:field]+tuple(words)+row[field+len(words):]
                elif action == "alias":
                    first, last, field, register = arguments
                    for pos in (first, last):
                        row = changed[pos]
                        changed[pos] = row[:field]+(before[register][0],)+row[field+1:]
                elif action == "short":
                    changed.pop()
                elif action != "same":
                    raise RuntimeError("unknown guard control")
                observer(before, before if action == "same" else after, changed)
        except ValueError as error:
            replies.append(str(error))
        else:
            replies.append("accepted")
    print(guards(profile+"-check", "\n".join(replies).encode(), data).decode(), end="")


def controls():
    path = os.environ.get("MAKOTO_TEST_TRANSIENT_RUN")
    if path:
        archive = Path(path)
        summary = epoch.validate(archive)
        inspect(archive, summary["heap_sha256"], control=True)
    elif not (os.environ.get("MAKOTO_TEST_TRANSIENT_LEAN") and os.environ.get("MAKOTO_TEST_LEAN_BIN")):
        subprocess.run(["sh", heap.HERE/"heap_guards/test.sh"], check=True)
    checked_kernel("TRANSIENT", "HeapTransientControls")


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        controls()
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="trusted local step_replay build directory")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--gmp", type=Path, default=heap.GMP)
    parser.add_argument("--run", type=Path, required=True, help="new capture or existing archive")
    parser.add_argument("--output", type=Path, required=True, help="fresh proof directory")
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    check((args.build is None) == (args.request is None), "supply both --build and --request or neither")
    if args.build is not None:
        capture(args.build, args.request, args.run, args.gmp)
    result = qualify(args.run, args.output, args.lean_bin)
    print(json.dumps(result["transient"], indent=2))
    print(f"Checked {len(result['modules'])} modules and {result['reports']} theorem reports.")
