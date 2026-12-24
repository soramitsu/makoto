"""Generate literal inputs for the entry, call boundaries and publication.

The caller has frozen the recordings in a private directory and compared
the boot request to the pinned digest. Read each even piece from the raw
stream. Framing of intervening packets locates bytes only. Acceptance
of the full stream is a separate check by the native replay.
"""
from hashlib import sha256
from mmap import ACCESS_READ, mmap
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = 8260
STEPS = 96


def little(blob):
    return int.from_bytes(blob, "little")


def words(blob, n):
    if len(blob) % n:
        raise ValueError("truncated checkpoint field")
    return [little(blob[p:p+n]) for p in range(0, len(blob), n)]


def buffers(raw, steps=STEPS, *, expected=SIZE):
    if len(raw) != expected:
        raise ValueError("bad entry stream length")
    offset = 0
    packets = []
    for _ in range(steps):
        if offset + 16 > len(raw):
            raise ValueError("truncated entry header")
        events, count, direction, n = raw[offset+12:offset+16]
        end = offset + 16 + events + 9*(count+n)
        if end > len(raw) or events < 12 or count > 32 or direction > 1 or n > 97:
            raise ValueError("bad entry packet bounds")
        packets.append((end-offset, little(raw[offset:end])))
        offset = end
    if offset != len(raw):
        raise ValueError("wrong entry record coverage")
    return packets


def literals(xs):
    return "[" + ", ".join(map(hex, xs)) + "]"


def generate(boot, opening, closing, pcs, raw, i, index):
    """Input and expected state have the PC, 97 slots, stack and publication."""
    steps = len(pcs)//4
    if not 0 < steps <= STEPS or len(opening) != 4976 or len(closing) != 4976:
        raise ValueError("wrong checkpoint length")
    before = words(opening[8:272], 8) + words(opening[272:784], 16)
    if before[32] & ~(15 << 28):
        raise ValueError("bad checkpoint flags")
    before[32] >>= 28
    after = words(closing[8:784], 8)
    packets = buffers(raw, steps, expected=SIZE if i == 0 else len(raw))
    rows = ",\n  ".join(f"({n},{hex(value)})" for n, value in packets)
    counts = [0, 0, 0]
    for _, value in packets:
        counts[(value >> 112) & 255] += (value >> 104) & 255
        counts[2] += (value >> 120) & 255
    reads, stores, changes = counts
    namespace = f"SailPiece{i:02d}"
    tests = ["run path pointer header initial records.tail = none",
             "run path pointer header initial ((37,0) :: records.tail) = none"]
    if i == 0:
        tests += ["run path 0 header initial records = none",
                  "run path pointer 0 initial records = none"]
    if i == 32:
        tests += ["run path pointer header { initial with index := 0 } records = none"]
    controls = " ∧\n    ".join(tests)
    source = f"""import SailEntry
namespace NiuePay.{namespace}
open SailEntry
set_option autoImplicit false
set_option maxRecDepth 32768
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 60000000
def initial : State := ⟨{hex(little(opening[:8]))}, fun i => {literals(before)}[i]?.getD 0,
  {hex(little(opening[784:4880]))}, {hex(little(opening[4880:4976]))}, {index}, 0, 0⟩
def pointer : Nat := {hex(little(boot[5216:5224]))}
def header : Nat := {hex(little(boot[5224:5416]))}
def records : List Buffer := [
  {rows}]
def checkpoint : Nat × List Nat × Nat × Nat × Nat × Nat × Nat :=
  ({hex(little(closing[:8]))}, {literals(after)}, {hex(little(closing[784:4880]))},
    {hex(little(closing[4880:4976]))}, {index+steps}, {reads}, {stores})
def path := piece {i}

theorem schedule : path = {literals([0x100174000+x for x in words(pcs, 4)])} ∧
    path.length = {steps} ∧ SegmentRetail.offset {i} = {index} ∧
    SegmentRetail.duration {i} = {steps} := by decide +kernel

theorem observed : (run path pointer header initial records).map result = some checkpoint := by
  decide +kernel

theorem unobserved : (advance pointer header {steps} initial).map result = some checkpoint := by
  rw [← schedule.2.1]
  exact independent observed

theorem controls :
    {controls} := by decide +kernel

#print axioms schedule
#print axioms observed
#print axioms unobserved
#print axioms controls
end NiuePay.{namespace}
"""
    info = dict(piece=i, index=index, steps=steps, data_reads=reads, data_writes=stores,
                register_changes=changes, bytes=len(raw), sha256=sha256(raw).hexdigest(),
                controls=len(tests))
    return namespace, source.encode(), info


def slices(run):
    """Walk packet boundaries without accepting stored file offsets."""
    offset = index = 0
    with (run/"instructions.bin").open("rb") as stream, mmap(stream.fileno(), 0, access=ACCESS_READ) as b:
        for i in range(33):
            size = (run/str(i)/"pc.bin").stat().st_size
            if not 0 < size <= 4*(20069979-index) or size % 4:
                raise ValueError("wrong PC extent")
            steps = size//4
            start = offset
            for _ in range(steps):
                if offset+16 > len(b):
                    raise ValueError("truncated packet stream")
                offset += 16+b[offset+12]+9*(b[offset+13]+b[offset+15])
            if offset > len(b):
                raise ValueError("packet past end of recording")
            if i % 2 == 0:
                if steps > STEPS or offset-start > 128 << 10:
                    raise ValueError("oversized caller piece")
                yield i, index, b[start:offset]
            index += steps
        if offset != len(b) or index != 20069979:
            raise ValueError("incorrect stream coverage")


def checkpoint(run, i):
    with (run/str(i)/"out").open("rb") as stream:
        return stream.read(4992)[16:]


def extend(sources, prints, report, run, boot):
    if (len(boot) != 50542768 or little(boot[24:32]) != 13 or
            words(boot[816:880], 8) != [0x30ffff000, 4096, 0x330000fa0, 96,
                                        0x320000000, 8, 0x320002000, 192]):
        raise ValueError("wrong boot image")
    sources["SailEntry"] = (HERE / "SailEntry.lean").read_bytes()
    prints["SailEntry"] = ("SailEntry", "written erase independent")
    observations = []
    for i, index, raw in slices(run):
        opening = checkpoint(run, i-1) if i else boot[:8]+boot[40:816]+boot[1024:5216]
        pcs = (run/str(i)/"pc.bin").read_bytes()
        name, module, info = generate(boot, opening, checkpoint(run, i), pcs, raw, i, index)
        sources[name] = module
        prints[name] = (name, "schedule observed unobserved controls")
        observations.append(info)
    fields = ("steps", "data_reads", "data_writes", "register_changes", "bytes", "controls")
    totals = [sum(x[k] for x in observations) for k in fields]
    if totals != [1472, 2488, 2992, 826, 107714, 37]:
        raise ValueError("unexpected caller coverage")
    report["entry"] = dict(zip(fields, totals, strict=True), pieces=observations,
                           slots=97, stack_bytes=4096, output_bytes=96)
