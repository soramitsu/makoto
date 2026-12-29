#!/usr/bin/env python3
"""Kernel-check the allocation records of the monitored Sail register heap.

Pack every little-endian row in original order, retaining all nine words.
The only extra data are untrusted order and predecessor witnesses and
high-water marks. Rechecking the finite certificates assumes complete
snapshots at storage changes and does not authenticate their producer.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
import stat
from pathlib import Path
from struct import iter_unpack, pack, unpack_from
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

if __package__:
    from .path_evidence import check, read_regular
else:
    from path_evidence import check, read_regular

HERE = Path(__file__).resolve().parent
SAMPLES = 20_069_980
ROOTS = 1391
MAX_ROWS = 32768
BITS = 9*64 + 5*16
PRINTS = {
    "HeapSafety": ("HeapSafety", "resolved byte bounded noWrap unique disjoint written frame redeemed live retired"),
    "HeapLayout": ("HeapLayout", "every extent membership entry ordering compare valid roots origin parent reserved bound"),
    "HeapEpoch": ("HeapEpoch", "checkedTransition same transitive survives resized noReturn stale replacement "
                  "unchanged epochs available across controls"),
    "HeapAccess": ("HeapAccess", "indexed limbs outside atTick reuse extend start"),
    "HeapProvenance": ("HeapProvenance", "rooted canonical oneRoot header authorized earlier preserve "
                       "fresh follows persistent"),
    "HeapABI": ("HeapABI", "exactProduct slot vector magnitude capacityBytes empty limb controls"),
    "HeapObserved": ("HeapObserved", "certificate layout safe owners changes frame retirement lineage pinned"),
}


def records(raw, samples):
    """Reject truncated, duplicate or out-of-order ticks before generation."""
    check(type(samples) is int and 2 <= samples <= SAMPLES, "invalid expected sample count")
    prior = -1
    cursor = 0
    while cursor+16 <= len(raw):
        tick, count = unpack_from("<QQ", raw, cursor)
        cursor += 16
        if count == 0:
            check(0 <= prior < tick == samples and cursor == len(raw), "invalid heap footer")
            return
        check(prior < tick < samples and (prior >= 0 or tick == 0), "invalid heap clock")
        stop = cursor+72*count
        check(ROOTS <= count <= MAX_ROWS and stop <= len(raw), "invalid heap snapshot bounds")
        data = raw[cursor:stop]
        yield tick, list(iter_unpack("<9Q", data))
        cursor = stop
        prior = tick
    raise ValueError("missing heap footer")


def shape(rows, prior, high):
    """Cheap rejection before the independent kernel checks."""
    seen = set()
    for i, row in enumerate(rows):
        owner, kind, parent, serial, base, size, align, start, n = row
        check(0 < base and 0 < size and base+size < 2**64 and
              (base, size) == (start, n) and align in (1, 2, 4, 8, 16) and
              base % align == 0, "invalid heap range")
        if i < ROOTS:
            check(row[:4] == (i, 0, 0, i+1), "invalid root")
        else:
            check(0 < parent <= i and rows[parent-1][0] == owner and
                  rows[parent-1][1] < kind <= 3 and rows[parent-1][8] >= 16 and
                  serial > ROOTS, "invalid allocation parent")
            check(kind == 1 or (align == 8 and
                  (size == 16 if kind == 2 else size % 8 == 0)), "invalid GMP shape")
        check(serial not in seen, "duplicate allocation identity")
        if serial <= high:
            check(serial in prior, "retired allocation returned")
            prev = prior[serial][1]
            check(prev[:2]+prev[3:] == row[:2]+row[3:], "altered persistent allocation")
        seen.add(serial)
    end = 1
    for row in sorted(rows, key=lambda x: x[4]):
        check(row[4] >= end, "overlapping object storage")
        end = row[4]+row[5]


def native(mode, *data):
    return run_checker("reconciliation/heap_witnesses", [mode], data)


def witnesses(rows, previous):
    """Pack address and serial ranks with their checked inverses."""
    if not rows:
        return []
    raw = b"".join(pack("<9Q", *row) for row in rows)
    prior = b"".join(pack("<2Q", serial, info[0]) for serial, info in previous.items())
    wire = native("pack", raw, prior)
    check(len(wire) == len(rows)*(BITS//8), "invalid packed witness count")
    return [int.from_bytes(word, "little") for word, in iter_unpack("<82s", wire)]


def expression(words, bits=BITS):
    """Balance the table lookup tree. Extraction reads only the low bits of one record."""
    def subtree(lo, hi):
        if hi-lo <= 64:
            data = sum(words[i] << (bits*(i-lo)) for i in range(lo, hi))
            check(all((data >> (bits*(i-lo))) % (1 << bits) == words[i] for i in range(lo, hi)),
                  "invalid packed block")
            return f"({hex(data)} >>> ({bits}*(i-{lo})))"
        mid = (lo+hi)//2
        return f"(if i < {mid} then {subtree(lo,mid)} else {subtree(mid,hi)})"
    return subtree(0, len(words))


def table(name, tick, high, words):
    return (f"def {name} : Stamp := ⟨{tick}, ⟨{len(words)}, {high}, fun i =>\n"
            f"  {expression(words)}⟩⟩")


def render(raw, samples):
    lines = ["import HeapProvenance", "", "namespace NiuePay.HeapObserved",
             "open HeapSafety HeapLayout HeapEpoch HeapAccess",
             "set_option autoImplicit false", "set_option maxRecDepth 80000",
             "set_option maxHeartbeats 30000000", "set_option exponentiation.threshold 2048", "",
             f"def samples : Nat := {samples}", ""]
    prior = {}
    high = births = retired = 0
    timeline = []
    replacement = None
    names = []
    for tick, rows in records(raw, samples):
        shape(rows, prior, high)
        ids = {row[3]: (index, row) for index, row in enumerate(rows)}
        high = max(high, max(ids))
        if prior:
            if replacement is None:
                retired_here = {r[4]: (i, r) for i, r in prior.values() if r[3] not in ids}
                for j, r in enumerate(rows):
                    if r[4] in retired_here:
                        pos, old = retired_here[r[4]]
                        if old[0] == r[0] and old[5] != r[5]:
                            replacement = dict(before=timeline[-1]["tick"], after=tick,
                                               old_index=pos, index=j, owner=r[0],
                                               old_id=old[3], new_id=r[3], old_size=old[5], size=r[5])
                            break
            births += len(ids.keys()-prior.keys())
            retired += len(prior.keys()-ids.keys())
        words = witnesses(rows, prior)
        name = f"state{len(names)}"
        lines += [table(name, tick, high, words), "",
                  f"private theorem safe{len(names)} : accept {name}.table = true := by decide +kernel"]
        if prior:
            lines.append(f"private theorem edge{len(names)} : transition {names[-1]}.table "
                         f"{name}.table = true := by decide +kernel")
        names.append(name)
        lines.append("")
        counts = Counter(row[1] for row in rows)
        timeline.append(dict(tick=tick, rows=len(rows), dynamic=len(rows)-ROOTS,
                             vectors=counts[1], headers=counts[2], limbs=counts[3],
                             roots=counts[0], high=high,
                             static_bytes=sum(row[5] for row in rows[:ROOTS]),
                             dynamic_bytes=sum(row[5] for row in rows[ROOTS:])))
        prior = ids
    tail = "(by decide)"
    for i in range(len(names)-1, 0, -1):
        tail = (f"(extend (s := state{i-1}) (next := state{i}) (by decide) "
                f"edge{i} safe{i} {tail})")
    lines += ["def changesAt : List Stamp := ["+", ".join(names[1:])+"]", "",
              "theorem certificate : timeline samples state0 changesAt = true := by",
              "  unfold changesAt", "  exact start (by decide) safe0 "+tail, ""]
    lines.append(THEOREMS)
    if replacement:
        lines.append(RESIZE.format(**replacement))
    lines.append("end NiuePay.HeapObserved")
    return ("\n".join(lines)+"\n").encode(), dict(
        heap_sha256=sha256(raw).hexdigest(), samples=samples, snapshots=timeline,
        new_ids=births, retired_ids=retired, in_place_resize=replacement,
        scope="register-root reservations and reported lifetimes at observed step boundaries")


THEOREMS = """def atSample (i : Nat) := current state0 changesAt i

theorem layout {i : Nat} (hi : i < samples) : accept (atSample i) = true :=
  (atTick certificate hi).1

theorem safe {i : Nat} (hi : i < samples) : Valid (regions (atSample i)) :=
  available certificate hi

theorem owners {i : Nat} (hi : i < samples) {r : Region} (h : r ∈ regions (atSample i)) :
    row (atSample i) r.owner ∈ regions (atSample i) ∧
    Root r.owner (row (atSample i) r.owner) ∧
    (r.kind = 0 → r = row (atSample i) r.owner) :=
  origin (layout hi) h

theorem changes {i j : Nat} (le : i ≤ j) (last : j < samples) :
    Follows (atSample i) (atSample j) := across certificate le last

theorem frame {i : Nat} (hi : i < samples) {before after : Memory} {log : List Store}
    {owner addr n a k : Nat} (done : run (regions (atSample i)) before log = some after)
    (other : ∀ s ∈ log, s.owner ≠ owner)
    (ref : resolve (regions (atSample i)) owner addr n = some a) (hk : k < n) :
    after (a+k) = before (a+k) := outside (safe hi) done other ref hk

theorem retirement {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k) (hk : k < samples)
    {x y : Region} (hx : x ∈ regions (atSample i)) (hy : y ∈ regions (atSample j))
    (addr : x.base = y.base) (newId : x.id ≠ y.id) (p w : Nat) :
    redeem (regions (atSample k)) x.owner x.id p w = none :=
  reuse certificate ij jk hk hx hy addr newId p w

theorem lineage {i j : Nat} (hi : i < samples) (hj : j < (atSample i).count) :
    HeapProvenance.Rooted (atSample i) (row (atSample i) j).owner j :=
  HeapProvenance.rooted (layout hi) hj

theorem pinned {i j k : Nat} (ij : i ≤ j) (hj : j < samples) (hk : k < 1391) :
    row (atSample i) k = row (atSample j) k :=
  unchanged (layout (Nat.lt_of_le_of_lt ij hj)) (layout hj) (changes ij hj) hk

#print axioms certificate
#print axioms layout
#print axioms safe
#print axioms owners
#print axioms changes
#print axioms frame
#print axioms retirement
#print axioms lineage
#print axioms pinned"""


RESIZE = """
theorem inPlace :
    let x := row (atSample {before}) {old_index}
    let y := row (atSample {after}) {index}
    (x.owner = {owner} ∧ y.owner = {owner} ∧ x.id = {old_id} ∧ y.id = {new_id} ∧
     x.size = {old_size} ∧ y.size = {size} ∧ x.base = y.base) ∧
    redeem (regions (atSample {before})) x.owner x.id x.base x.size = some x.base ∧
    redeem (regions (atSample {after})) y.owner y.id y.base y.size = some y.base ∧
    ∀ k, {after} ≤ k → k < samples → ∀ p w,
      redeem (regions (atSample k)) x.owner x.id p w = none := by
  dsimp only
  have old : {old_index} < (atSample {before}).count := by decide
  have new : {index} < (atSample {after}).count := by decide
  refine ⟨by decide, HeapProvenance.authorized (layout (by decide)) old,
    HeapProvenance.authorized (layout (by decide)) new, ?_⟩
  intro k le hk
  exact retirement (i := {before}) (by decide) le hk (membership.mpr ⟨_,old,rfl⟩)
    (membership.mpr ⟨_,new,rfl⟩) (by decide) (by decide)

#print axioms inPlace"""


FIRST = {
    "RetailDecode": ("RetailDecode", ""),
    "HeapFirstData": ("HeapFirstData", ""),
    "HeapFirst": ("HeapFirst", "packet instruction change capacity before after refresh retired "
                  "expanded invalidated continuous"),
}


def prefix(path, size):
    """Consume a fixed-size observation without following symlinks or allocating the trace."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY
    try:
        meta = path.lstat()
        check(stat.S_ISREG(meta.st_mode) and size <= meta.st_size, "invalid first-step observation")
        with os.fdopen(os.open(path, flags), "rb") as stream:
            opened = os.fstat(stream.fileno())
            check(os.path.samestat(meta, opened) and meta.st_size == opened.st_size,
                  "changed first-step observation")
            data = stream.read(size)
            check(len(data) == size, "short first-step observation")
            return data
    except OSError as err:
        raise ValueError("missing first-step observation") from err


def first_data(path, raw, report):
    """Bind the initial PC, SP, one whole instruction packet and the monitor's first resize."""
    opening = prefix(path.parent/"opening.bin", 280)
    packet = prefix(path.parent/"instructions.bin", 37)
    check(unpack_from("<3Q", opening) == (0x5341494c, 0, 0x100177628) and
          unpack_from("<Q", opening, 272)[0] == 0x30ffff5b0, "unexpected first boot")
    check(packet == pack("<QI4B12BBQ", 0x10017762c, 0xd10083ff, 12, 0, 0, 1,
                         *range(39,31,-1), 3, 2, 1, 0, 31, 0x30ffff590), "unexpected first step")
    resize = report["in_place_resize"]
    check(resize == dict(before=0, after=1, old_index=1877, index=1878, owner=1319,
                         old_id=61940, new_id=76253, old_size=8, size=16),
          "different cycle-count resize")
    snapshots = records(raw, report["samples"])
    before, after = next(snapshots)[1], next(snapshots)[1]
    check(len(before) == 1887 and len(after) == 1888 and
          after[1432][:4] == (853, 3, 1432, 76246) and after[1432][5] == 8,
          "different physical-count allocation")
    address, physical = before[1877][4], after[1432][4]
    report["first"] = dict(opening_prefix_sha256=sha256(opening).hexdigest(),
                           packet_sha256=sha256(packet).hexdigest(), address=address, physical=physical)
    return ("namespace NiuePay.HeapFirstData\n"
            f"def opening : Nat := {hex(int.from_bytes(opening, 'little'))}\n"
            f"def record : Nat := {hex(int.from_bytes(packet, 'little'))}\n"
            f"def cycleAddress : Nat := {hex(address)}\n"
            f"def countAddress : Nat := {hex(physical)}\n"
            "end NiuePay.HeapFirstData\n").encode()


WATCH = {
    "HeapWatchData": ("HeapWatchData", ""),
    "HeapWatch": ("HeapWatch", "complete entry clocks arithmetic update physical stages ranges resident stale disjoint"),
}


def watch_data(path, report):
    raw = read_regular(path.parent/"epoch.bin", 76*64, "invalid allocator observations")
    check(report["samples"] == 2 and len(raw) == 76*64 and sha256(raw).hexdigest() ==
          "60c528f90a625fe9ab5d947a3b28533d773701eb6db994fa0246a6e139d53775",
          "different first-step allocator observations")
    if __package__:
        from . import sail_heap_epoch
    else:
        import sail_heap_epoch
    observation = sail_heap_epoch.validate(path.parent)
    check(path.name == "heap.bin" and observation["heap_sha256"] == report["heap_sha256"] and
          observation["instruction_sha256"] == report["first"]["packet_sha256"] and
          observation["epoch_sha256"] == sha256(raw).hexdigest() and observation["same_address"],
          "different input to isolated monitor")
    report["epoch_sha256"] = observation["epoch_sha256"]
    report["counts_sha256"] = observation["counts_sha256"]
    return ("namespace NiuePay.HeapWatchData\n"
            f"def raw : Nat := {hex(int.from_bytes(raw, 'little'))}\n"
            "end NiuePay.HeapWatchData\n").encode()


def proof_inputs(path, *, samples=SAMPLES, first=False, epoch=False):
    raw = read_regular(path, 64 << 20, "invalid heap recording")
    data, report = render(raw, samples)
    sources = {name: (data if name == "HeapObserved" else (HERE/(name+".lean")).read_bytes())
               for name in PRINTS}
    report["data_sha256"] = sha256(data).hexdigest()
    prints = PRINTS.copy()
    if report["in_place_resize"]:
        namespace, names = prints["HeapObserved"]
        prints["HeapObserved"] = namespace, names+" inPlace"
    if first or epoch:
        observed = first_data(path, raw, report)
        for name in FIRST:
            sources[name] = observed if name == "HeapFirstData" else (HERE/(name+".lean")).read_bytes()
        prints.update(FIRST)
    if epoch:
        sources["HeapWatchData"] = watch_data(path, report)
        sources["HeapWatch"] = (HERE/"HeapWatch.lean").read_bytes()
        prints.update(WATCH)
    return sources, prints, report


def qualify(path, output, lean_bin, *, samples=SAMPLES, first=False, epoch=False):
    sources, prints, report = proof_inputs(path, samples=samples, first=first, epoch=epoch)
    return check_sources(sources, prints, report, output, lean_bin)


def check_sources(sources, prints, report, output, lean_bin):
    if __package__:
        from . import residual_verify
    else:
        import residual_verify
    output.mkdir()
    out = output/"lean"
    out.mkdir()
    version, modules = residual_verify.prove(sources, out, lean_bin, prints=prints)
    check(version.startswith("Lean (version 4.30.0,") and list(modules) == list(prints),
          "incomplete heap qualification")
    report.update(version=version, modules=modules,
                  reports=sum(len(m["theorems"]) for m in modules.values()))
    (output/"report.json").write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")
    return report


def fixture_records(mode):
    data = native(mode)
    offset = 0
    while offset < len(data):
        check(offset+8 <= len(data), "short heap fixture length")
        size, = unpack_from("<Q", data, offset)
        offset += 8
        check(offset+size <= len(data), "short heap fixture")
        yield data[offset:offset+size]
        offset += size


def observe(mode, result, raw, name):
    sources, prints, report = result
    reply = encoded([list(sources), list(prints), prints, report])
    print(native(mode, reply, raw, sources[name]).decode(), end="")


def kernel_controls(timeline):
    snapshots = records(timeline, 33)
    before, after = next(snapshots)[1], next(snapshots)[1]
    prior = {r[3]: (i, r) for i, r in enumerate(before)}

    def packed(rows, previous):
        return b"".join(w.to_bytes(BITS//8, "little") for w in witnesses(rows, previous))

    data = native("kernel", packed(before, {}), packed(after, prior))
    modules = os.environ.get("MAKOTO_TEST_HEAP_LEAN")
    tools = os.environ.get("MAKOTO_TEST_LEAN_BIN")
    if modules and tools:
        with TemporaryDirectory() as tmp:
            (Path(tmp)/"Probe.lean").write_bytes(data)
            env = dict(os.environ, LEAN_PATH=str(Path(modules).resolve()))
            lean = Path(tools).resolve()/"lean"
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "Probe.lean"],
                           cwd=tmp, env=env, check=True)


def controls():
    timeline, single, first, boot, packet, *changes = fixture_records("examples")
    replies = []

    def record(operation, *args, **kwargs):
        try:
            operation(*args, **kwargs)
        except ValueError as error:
            replies.append(str(error))
        else:
            replies.append(None)

    for raw in fixture_records("malformed"):
        record(render, raw, 33)
    for samples in json.loads(native("counts")):
        record(render, single, samples)

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root/"heap.bin"
        path.write_bytes(timeline)
        record(proof_inputs, path)
        observe("timeline", proof_inputs(path, samples=33), timeline, "HeapObserved")
        path.write_bytes(single)
        observe("single", proof_inputs(path, samples=33), single, "HeapObserved")
        link = root/"other"
        link.symlink_to(path)
        record(proof_inputs, link, samples=33)
        path.write_bytes(first)
        opening = root/"opening.bin"
        instructions = root/"instructions.bin"
        opening.write_bytes(boot)
        instructions.write_bytes(packet)
        initial = proof_inputs(path, samples=2, first=True)
        observe("first", initial, packet, "HeapFirstData")
        (root/"epoch.bin").write_bytes(bytes(76*64))
        record(proof_inputs, path, samples=2, epoch=True)
        for changed in changes[:-2]:
            instructions.write_bytes(changed)
            record(first_data, path, first, initial[2])
        instructions.write_bytes(packet)
        for changed in changes[-2:]:
            opening.write_bytes(changed)
            record(first_data, path, first, initial[2])
    print(native("refusals", encoded(replies)).decode(), end="")
    kernel_controls(timeline)

    epoch = os.environ.get("MAKOTO_TEST_EPOCH_RUN")
    if epoch:
        path = Path(epoch)/"heap.bin"
        observed = proof_inputs(path, samples=2, epoch=True)
        observe("epoch", observed, (path.parent/"epoch.bin").read_bytes(), "HeapWatchData")


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        controls()
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("heap", "output", "lean-bin"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--samples", type=int, default=SAMPLES, help="expected sample count including boot")
    parser.add_argument("--first", action="store_true", help="include the opening and first instruction")
    parser.add_argument("--epoch", action="store_true", help="check the isolated two-sample epoch trace")
    args = parser.parse_args()
    result = qualify(args.heap, args.output, args.lean_bin, samples=args.samples,
                     first=args.first, epoch=args.epoch)
    print(f"Checked {result['samples']} samples, {len(result['snapshots'])} heap snapshots, "
          f"{len(result['modules'])} modules and {result['reports']} theorem reports.")
