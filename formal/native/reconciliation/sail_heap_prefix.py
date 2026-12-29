"""Check all reported allocation and guard lifetimes in the 96-step retail entry.

Only use --build with a trusted local build. An archived run is read as
bounded data. The guard dictionary encodes the entire wire log. Use
--controls with MAKOTO_TEST_PREFIX_RUN for archive mutations and, optionally,
MAKOTO_TEST_PREFIX_LEAN and MAKOTO_TEST_LEAN_BIN for kernel checks.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from struct import iter_unpack, pack, unpack_from
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import sail_heap_transient as transient
else:
    import sail_heap_transient as transient

epoch, cert, heap = transient.epoch, transient.cert, transient.heap
read, check = transient.read, transient.check
STEPS, EVENTS, BORROWS = 96, 442036, 28
FINAL = (85689, 74620, 84150, 9530, 148, 34816, 571560)
POST = "13196c7d65233f0a19f79c63a3c0653abf9276626a570b5847e416a4544900f8"
SCHEDULE = "a9da9e3bd12d014af9c504cb78d033b8d32e4eeddd23a6a2952e5d4ac9f65692"
PINNED = {
    "opening.bin": (50542544, epoch.OPENING),
    "instructions.bin": (8260, "574002ec18ca238cfa4f3053b157d5e2dee55c41be1fe088cb527858618390f6"),
    "0/pc.bin": (384, "ed1d2fa95298aa91c25ec2f2c1fea2d09fb5253b21871df55ab51e5639e45483"),
    "0/out": (542544, "9da3d737ee42ea64eee5022b9666d2ac43cddfa81158645372d6cbe1d9613b27"),
    "0/memory.bin": (541968, "c81ce187be80694d29e8acf1ba02fa1e3a4583364d2a2859281bfc1345cdec60"),
}


def instrument(work):
    transient.instrument(work)
    (work/"sail_heap_epoch.c").write_bytes((heap.HERE/"sail_heap_prefix.c").read_bytes())
    # Stack reservations are independent of the heap serial counter. Their
    # single register slot is live only between the two sail_heap_stack hooks.
    for name, edits in {
        "sail_heap_transient.h": (
            ("actions[8192]", "actions[500000]"),
            ("action_count < 8192", "action_count < 500000"),
            ("static void record_bits(", "static struct block stack_header;\nstatic void record_bits("),
            ('    ensure(!borrowed, "unexpected borrowed header");\n', ""),
            ("const struct block *b = lookup(ptr);",
             "const struct block *b = borrowed && ptr == borrowed ? &stack_header : lookup(ptr);"),
        ),
        "sail_heap.c": (
            ("    borrowed=addr;", """
    if (during_step) {
        if (addr) stack_header=(struct block){(uintptr_t)addr,sizeof(mpz_t),(1ULL<<32)+borrows,0,0};
        record_action(addr ? CREATE_BLOCK : DROP_BLOCK,&stack_header,0,0,0,0);
    }
    borrowed=addr;"""),
        ),
        "vector_continuous.h": (
            ("    epoch_install();",
             "    extern void prefix_save(uint64_t,const unsigned char *), prefix_finish(void);\n"
             "    epoch_install();"),
            ("        step_close();\n        sail_heap_close();\n        return 0;\n        if (z_PC == target) {",
             "        prefix_save(stream.pc,stream.fetch);\n        if (z_PC == target) {\n"
             "            prefix_finish();"),
            ("            previous = steps;",
             "            step_close();\n            sail_heap_close();\n            return 0;"),
        ),
    }.items():
        src = (work/name).read_text()
        for old, new in edits:
            check(src.count(old) == 1, "different entry probe anchor")
            src = src.replace(old, new)
        (work/name).write_text(src)


def capture(build, request, run, gmp=heap.GMP):
    epoch.capture(build, request, run, gmp, instrument=instrument)


def read_wire(run):
    pins = dict(PINNED)
    pins.update({
        "cuts.bin": (40*STEPS, "9087b7a531585b86a6b93cc705080ef11372dd6c46f7c366cf32176b1274d12b"),
        "heap-counts.bin": (96, "7b15778a7ab2313f3a57140fcb5278998ed6511f979c39d782fc663a175a879a"),
    })
    blobs = {}
    for name, (size, digest) in pins.items():
        blob = read(run/name, size, "invalid "+name)
        check(len(blob) == size and sha256(blob).hexdigest() == digest, "changed "+name)
        blobs[name] = blob
    cuts = list(iter_unpack("<5Q", blobs["cuts.bin"]))
    pcs = [0x100174000+offset for offset, in iter_unpack("<I", blobs["0/pc.bin"])]
    packets = json.loads(heap.run_checker("reconciliation/entry_pieces", ["buffers"], [blobs["instructions.bin"]]))
    previous = 0
    for (start, model, end, pc, word), (_, literal), here, after in zip(
            cuts, packets, pcs, pcs[1:]+[0x1001b89d0], strict=True):
        packet = int(literal, 16)
        check(pc == here and (packet >> 64) % 2**32 == word and packet % 2**64 == after,
              "new PC or fetch")
        check(start == previous and start < model and end == model+64, "different model or observer span")
        previous = end
    check(previous == EVENTS, "bad prefix length")
    return cuts, {name: digest for name, (_, digest) in pins.items()}


def parse(run):
    cuts, pinned = read_wire(run)
    raw = read(run/"heap.bin", heap.MAX_HEAP, "invalid register snapshots")
    snapshots = list(cert.records(raw, STEPS+1))
    check([k for k, _ in snapshots] == [0, 1], "different register change boundaries")
    old, new = [rows for _, rows in snapshots]
    for name, size in (("before.bin", 56+32*transient.INITIAL[1]), ("after.bin", 56+32*FINAL[1]),
                       ("transient.bin", 72*EVENTS)):
        blob = read(run/name, size, "invalid "+name)
        check(len(blob) == size, "wrong size "+name)
        pinned[name] = sha256(blob).hexdigest()
        if name == "before.bin":
            before = transient.table(blob, transient.INITIAL, transient.PRE)
        elif name == "after.bin":
            after = transient.table(blob, FINAL, POST)
        else:
            events = list(iter_unpack("<9Q", blob))
    transient.include_registers(before, old)
    transient.include_registers(after, new)
    pinned["heap.bin"] = sha256(raw).hexdigest()
    return old, new, cuts, before, after, events, pinned


def replay(before, after, events, cuts):
    lives, touched, report = transient.replay(
        before, after, events, length=EVENTS, expected=SCHEDULE, final=FINAL, borrows=BORROWS)
    stack = None
    for start, model, end, *_ in cuts:
        for i in range(start, model):
            op, serial, *_ = events[i]
            if serial >= 2**32:
                if op == transient.CREATE:
                    stack = serial
                if op == transient.DROP:
                    stack = None
        check(stack is None, "borrow crosses step")
        for j in range(32):
            slot = events[model+2*j]
            hdr = events[model+2*j+1]
            check(slot[0] == transient.VECTOR and slot[5:8] == (32, 16, j)
                  and hdr[0] == transient.HEADER, "different observer guards")
        check(end == model+64, "unexpected observer count")
    report.update(borrowed=BORROWS, heap_transient=report["transient"]-BORROWS,
                  schedule_sha256=SCHEDULE, model_events=EVENTS-64*STEPS, adapter_events=64*STEPS)
    return lives, touched, report


def compress(events, cuts):
    """Number the original guard runs in Makoto. Expand independently below."""
    raw = b"".join(pack("<9Q", *event, *((0,)*(9-len(event)))) for event in events)
    spans = b"".join(pack("<5Q", *cut) for cut in cuts)
    wire = transient.guards("compress", raw, spans)
    count, = unpack_from("<Q", wire)
    stop = 8+count*16
    check(count <= len(events) and stop <= len(wire) and (len(wire)-stop)%40 == 0,
          "invalid guard dictionary layout")
    chunks = list(iter_unpack("<2Q", wire[8:stop]))
    nodes = list(iter_unpack("<5Q", wire[stop:]))
    anchors = [offset for offset, _ in chunks]
    return anchors, {k: i for i, k in enumerate(anchors)}, nodes, chunks


def expand(events, anchors, nodes, chunks):
    """Round-trip the actual indices, preserving duplicate occurrences."""
    def block(j):
        n, lo, _, a, b = nodes[j]
        if n == 1:
            yield events[anchors[lo]]
        else:
            yield from block(a)
            yield from block(b)
    for i, (_, ref) in enumerate(chunks):
        yield events[anchors[i]]
        if ref:
            yield from block(ref-1)


def encoded(rows, schema, size):
    words = [int.from_bytes(pack(schema, *r), "little") for r in rows]
    return f"(fun i => {cert.expression(words, size)})"


def render(lives, touched, events, cuts, old, new):
    anchors, index, nodes, chunks = compress(events, cuts)
    check(list(expand(events, anchors, nodes, chunks)) == events, "lossy guard dictionary")
    check((len(anchors), len(nodes)) == (31520, 7997), "different guard dictionary shape")

    def tick(k):
        if k == len(events)+1:
            return len(anchors)+1
        return index[k-1]+1 if k else 0

    compact = {k: [*r[:3], tick(r[3]), tick(r[4])] for k, r in lives.items()}
    data = transient.render(compact, touched, [events[k] for k in anchors], old, new,
                            count=12483, namespace="HeapPrefixData")
    points = [(index[start], index[model], index[end-1]+1, start, model, end, pc, word)
              for start, model, end, pc, word in cuts]
    layout = f"""import HeapPrefix
namespace NiuePay.HeapPrefixIndex
def wire : HeapPrefix.Wire := ⟨{len(events)}, {len(nodes)},
  {encoded(nodes, '<5H', 80)},
  {encoded(chunks, '<IH', 48)}⟩
def cuts := {encoded(points, '<3H3IQI', 240)}
end NiuePay.HeapPrefixIndex
"""
    return data, layout.encode(), dict(anchors=len(anchors), nodes=len(nodes), reservations=12483,
                                       repeated=EVENTS-len(anchors), chunks=sum(bool(k) for _, k in chunks))


def checks():
    # Split closed reductions to bound the kernel's working set. Join
    # each family by proof, including the exact length of the last block.
    lines = ["""import HeapPrefixIndex
import HeapPrefixData

namespace NiuePay.HeapPrefixChecks
open HeapLayout HeapTransient HeapPrefix HeapPrefixData HeapPrefixIndex
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000
private theorem join (p : Nat → Bool) (n k total : Nat) (shape : total = n+k)
    (a : all p n = true) (b : all (fun i => p (n+i)) k = true) : all p total = true := by
  subst total
  induction k with
  | zero => exact a
  | succ k ih =>
    obtain ⟨y,x⟩ := Bool.and_eq_true_iff.mp b
    exact Bool.and_eq_true_iff.mpr ⟨y,ih x⟩
"""]
    for name, fn, n in (("lifeOk", "lifetime trace", 12483),
                        ("opOk", "operation trace", 31520),
                        ("nodeOk", "validNode trace wire", 7997),
                        ("chunkOk", "validChunk trace wire", 31520)):
        proof = name+"0"
        for i in range(0, n, 4096):
            j = min(n-i, 4096)
            test = f"(fun x => {fn} ({i}+x))" if i else f"({fn})"
            lines.append(f"private theorem {name}{i} : all {test} {j} = true := by decide +kernel")
            if i:
                proof = f"(join ({fn}) {i} {j} {i+j} (by decide) {proof} {name}{i})"
        lines.append(f"private theorem {name} : all ({fn}) {n} = true := {proof}\n")
    lines.append("""private theorem combine (h : History) (w : Wire) (l m n : Nat)
    (hl : l = h.count) (hm : m = h.length) (hn : n = w.count)
    (first : decide (offset h w 0 = 0) = true)
    (a : all (lifetime h) l = true) (b : all (operation h) m = true)
    (c : all (validNode h w) n = true) (d : all (validChunk h w) m = true) :
    acceptTrace h = true ∧ valid h w = true := by
  subst l m n
  exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨first,c⟩,d⟩⟩

private theorem certificate : acceptTrace trace = true ∧ valid trace wire = true :=
  combine trace wire 12483 31520 7997 rfl rfl rfl (by decide) lifeOk opOk nodeOk chunkOk
theorem checked : acceptTrace trace = true := certificate.1
theorem complete : valid trace wire = true := certificate.2
#print axioms checked
#print axioms complete
end NiuePay.HeapPrefixChecks
""")
    return "\n".join(lines).encode()


PRINTS = {
    "HeapTransient": transient.PRINTS["HeapTransient"],
    "HeapPrefix": ("HeapPrefix", "ordered covers monotone unique repeatGuard bracket between vector header "
                   "limb sentinel retirement resize"),
    "HeapPrefixData": ("HeapPrefixData", ""),
    "HeapPrefixIndex": ("HeapPrefixIndex", ""),
    "HeapPrefixChecks": ("HeapPrefixChecks", "checked complete"),
    "HeapPrefixRun": ("HeapPrefixRun", "schedule coverage spans guards noReturn everyResize bound throughout "
                      "allocated resident afterSub intervals stack"),
}


def qualify(run, output, lean_bin):
    old, new, cuts, before, after, events, pins = parse(run)
    lives, touched, summary = replay(before, after, events, cuts)
    data, index, dictionary = render(lives, touched, events, cuts, old, new)
    sources, prints, report = cert.proof_inputs(run/"heap.bin", samples=STEPS+1)
    check(report["heap_sha256"] == pins["heap.bin"], "register snapshots changed")
    generated = {"HeapPrefixData": data, "HeapPrefixIndex": index, "HeapPrefixChecks": checks()}
    for name in PRINTS:
        sources[name] = generated[name] if name in generated else (heap.HERE/(name+".lean")).read_bytes()
    prints.update(PRINTS)
    report.update(steps=STEPS, events=summary, compression=dictionary, files=pins,
                  scope="isolated entry segment, reported allocator and borrow intervals and vector/lbits "
                        "guards, including the step observer, register reservations and touched identities")
    return cert.check_sources(sources, prints, report, output, lean_bin)


def controls():
    events = [(tag,) for tag in (4, 2, 0, 2, 4, 3, 3, 1, 2, 4)]
    anchors, _, nodes, chunks = compress(events, [])

    def expanded():
        return bytes(e[0] for e in expand(events, anchors, nodes, chunks))

    normal = expanded()
    n, lo, hi, a, b = nodes[-1]
    nodes[-1] = (n, lo, hi, b, a)
    print(transient.guards("roundtrip", bytes(anchors), normal, expanded()).decode(), end="")

    path = os.environ.get("MAKOTO_TEST_PREFIX_RUN")
    if path:
        archive = Path(path)
        old, new, cuts, before, after, events, _ = parse(archive)
        lives, touched, report = replay(before, after, events, cuts)
        _, _, dictionary = render(lives, touched, events, cuts, old, new)
        counts = [report[k] for k in ("events", "heap_transient", "resizes")]
        counts.extend(dictionary[k] for k in ("anchors", "nodes", "repeated"))
        with TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            (scratch/"0").mkdir()
            for name in (*PINNED, "cuts.bin", "heap-counts.bin"):
                (scratch/name).write_bytes((archive/name).read_bytes())

            def change_file(name):
                target = scratch/name
                raw = target.read_bytes()
                target.write_bytes(raw[:-1]+bytes([raw[-1] ^ 1]))
                try:
                    read_wire(scratch)
                finally:
                    target.write_bytes(raw)

            transient.observe("prefix", events, before, after,
                              lambda b, a, e: replay(b, a, e, cuts), counts, change_file=change_file)
    transient.checked_kernel("PREFIX", "HeapPrefixControls")


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        controls()
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="trusted local step_replay build")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--run", type=Path, required=True, help="new if capturing, existing if replaying")
    parser.add_argument("--gmp", type=Path, default=heap.GMP)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    check((args.build is None) == (args.request is None), "supply both --build and --request or neither")
    if args.build is not None:
        capture(args.build, args.request, args.run, args.gmp)
    print(json.dumps(qualify(args.run, args.output, args.lean_bin), indent=2))
