"""Lift one linked AArch64 record_batch into two finite Lean decision trees.

The two cut points are the entry and the first indexed load. A path either
returns with the ABI restored or re-establishes every live location at that
load. Memory is modelled by separate, aligned objects, not numerical addresses.
Lean checks these candidate expressions by interpreting the actual words.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from core_binding import checker_path, encoded, run_checker

SYMBOL = "_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"
WRAPPER = "_4main6corpus3ffi12record_batch"
ADAPTER = "reconciliation/batch_adapter"
TIMED = "reconciliation/timed_closure"
RESULT = "sl sh cl ch wl wh ql qh m p pl ph".split()
NAMES = "kind scheduled collected waived count assessedCount assessedFee flags".split()
FIELDS = "m sh sl ch cl wh wl p qh ql ph pl".split()
COLUMNS = "k s c w n ac af f".split()
WALK = "reconciliation/batch_walk"


# The emulator keeps a typed view so it can test changed instruction
# regions independently. The image and caller readers consume the bytes.
@dataclass(frozen=True)
class Caller:
    first: int
    adapter: int
    batch: int
    panic: int
    closure: bytes
    bridge: bytes

    def packet(self):
        return [self.first, self.adapter, self.batch, self.panic,
                self.closure.hex(), self.bridge.hex()]


CALLER_DIR = Path(__file__).resolve().parent
CALLER_PINS = CALLER_DIR / "timed_closure/caller-links.json"
_pin_bytes = CALLER_PINS.read_bytes()
require(sha256(_pin_bytes).hexdigest() == "13b81faf4fec2db64c150ccc876f300b9ffdde036918b2ca7847330388659cb7",
        "changed adaptive caller pins")
CALLER_LINKS = json.loads(_pin_bytes)
CALLER_BODIES = CALLER_LINKS["bodies"]
CALLER_SITES = tuple(CALLER_LINKS["sites"])
BEFORE, AFTER = (row[0] for row in CALLER_LINKS["fixtures"][3:5])


def extract_caller(path, fixture):
    data = run_checker(TIMED, ["caller-file", path], ())
    index = run_checker("image", ["index"], [data])
    selectors = run_checker(TIMED, ["caller-select"], [data, index])
    code = run_checker("image", ["code"], [data, selectors])
    row = encoded(["caller", *fixture])
    reply = json.loads(run_checker(TIMED, ["caller-extract"], [data, code, row]))
    return Caller(*reply[:4], bytes.fromhex(reply[4]), bytes.fromhex(reply[5]))


def caller_source(*callers):
    return run_checker(TIMED, ["caller-source"], [encoded([c.packet() for c in callers])],
                       trailing=[CALLER_DIR])


def replay_caller(source, tools):
    with tempfile.TemporaryDirectory(prefix="caller-replay-") as tmp:
        path = Path(tmp) / "AdaptiveCaller.lean"
        path.write_bytes(source)
        command = ["sh", CALLER_DIR / "timed_closure/replay.sh", path, tools.resolve(),
                   checker_path(TIMED), "0"]
        result = subprocess.run(command, capture_output=True)
    require(result.returncode == 0, result.stderr.decode())
    return json.loads(result.stdout)


def unique(image, suffix):
    names = [s for s in image._symbols if s.endswith(suffix)]
    require(len(names) == 1, f"ambiguous or absent timing symbol {suffix}")
    address, raw = image.symbol(names[0])
    require(address % 4 == 0 and image.function(address) == (names[0], raw),
            "ambiguous timing entry")
    return address, raw


def timing_reader(mode, raw, base, wrapper, panic, *extra):
    """Run the independent Makoto reader on an extracted closure."""
    args = [str(base), str(wrapper), str(panic), *extra]
    return json.loads(run_checker(TIMED, [mode], [raw], trailing=args))


def timing_calls(raw, base, wrapper, panic):
    return list(map(tuple, timing_reader("read", raw, base, wrapper, panic)))


def timing_lift(path, controls=False):
    image = Image(path)
    base, body = unique(image, "_4main6corpus3runs_0B5_")
    wrapper, _ = unique(image, WRAPPER)
    handlers = [s for s in image._symbols if "4core9panicking13assert_failedTyhE" in s]
    require(len(handlers) == 1, "ambiguous assertion handler")
    panic = image.address(handlers[0])
    template = Path(__file__).with_name("Timed.lean.in")
    result = timing_reader("lift-controls" if controls else "lift", body, base, wrapper, panic,
                           template, str(frame_bytes(path)))
    report = result["report"]
    report["calls"] = list(map(tuple, report["calls"]))
    return result["source"], report


def compare_images(archived, rebuilt):
    selectors = encoded(["*" + WRAPPER, SYMBOL])
    return json.loads(run_checker("image", ["relink", archived, rebuilt], [selectors]))


def prove_projection(sources, out, lean_bin, *, prints):
    """Preserve import order while handing off fresh sources to the native reader."""
    with tempfile.TemporaryDirectory(prefix="projection-") as tmp:
        work = Path(tmp).resolve()
        modules = {name: text.decode() for name, text in sources.items()}
        (work / "sources").write_bytes(json.dumps(modules, separators=(",", ":"), ensure_ascii=False).encode())
        (work / "prints").write_bytes(encoded(prints))
        tool = ["sh", CALLER_DIR / "projection/compile.sh", work, out.resolve(), lean_bin.resolve(),
                checker_path("reconciliation/projection"), checker_path("reconciliation/lean_schedule")]
        checked = subprocess.check_output(tool)
        return (work / "version").read_text().strip(), json.loads(checked)


def adapter_bytes(data):
    """Read both functions from the same immutable image buffer."""
    selectors = json.dumps(["*" + WRAPPER, SYMBOL]).encode()
    (start, raw), (target, _) = json.loads(run_checker("image", ["code"], [data, selectors]))
    return start, target, bytes.fromhex(raw)


def adapter_link(path):
    return adapter_bytes(Path(path).read_bytes())


def adapter_project(start, target, raw, *, controls=False):
    mode = "controls" if controls else "project"
    return json.loads(run_checker(ADAPTER, [mode, str(start), str(target)], [raw]))


def adapter(path, *, controls=False):
    return adapter_project(*adapter_link(path), controls=controls)


def llvm_operation(family, default_count):
    """Single-instruction interface for tools that supply custom operands."""
    def operation(text, word, base, count=default_count):
        args = ["one", str(family), str(base), str(count), str(word)]
        return run_checker("reconciliation/llvm_batch", args, [text.encode()]).decode()

    operation.llvm_family = family
    return operation


def llvm_listing(listing, base, raw, count, parse, *, symbol=True):
    """Validate all addresses and bytes in one call, before decoding operands."""
    family = getattr(parse, "llvm_family", None)
    # Explicit families decode in one batch. Custom readers receive the
    # checked text and the original word at each instruction position.
    args = ["listing" if symbol else "rows", str(family if family is not None else 4),
            str(base), str(count)]
    rows = json.loads(run_checker("reconciliation/llvm_batch", args, [listing.encode(), raw]))
    require(len(rows) == count, "wrong LLVM row count")
    if family is not None:
        return rows
    return [parse(text, struct.unpack_from("<I", raw, i * 4)[0], base, count)
            for i, text in enumerate(rows)]


def disassemble(objdump, data, base, raw, log, *, count, parse):
    """Pass a private snapshot to LLVM, including for the deferred and count audits."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "image"
        path.write_bytes(data)
        listing = subprocess.check_output(
            [objdump, "--disassemble-symbols=" + SYMBOL, "--print-imm-hex", path], text=True)
    log.write_text(listing.replace(str(path) + ":\tfile format", "image:\tfile format", 1),
                   encoding="utf-8")
    return llvm_listing(listing, base, raw, count, parse)


def entry_axioms(family, log):
    return json.loads(run_checker("reconciliation/llvm_batch", ["entry-axioms", family],
                                  [log.read_bytes()]))


def linked(path):
    image = Image(path)
    address, raw = image.symbol(SYMBOL)
    require(address % 4 == 0 and image.function(address) == (SYMBOL, raw),
            "ambiguous record_batch entry")
    require(not any(address - 8 < p < address + len(raw) for p in image.patches),
            "runtime patches in batch instructions")
    return raw


def frame_bytes(path):
    raw = linked(path)
    size = int(run_checker(TIMED, ["frame"], [raw]))
    return size if size else grouped_frame(Image(path), raw)


def grouped_frame(image, raw):
    """Bind both live bodies to the same checked snapshot."""
    selectors = json.dumps([SYMBOL, "_mk_fn7"]).encode()
    (entry, code), (target, scalar) = json.loads(run_checker("image", ["code"], [image.data, selectors]))
    require(bytes.fromhex(code) == raw, "different grouped fallback")
    return int(run_checker(TIMED, ["grouped-frame"], [raw, bytes.fromhex(scalar)],
                           trailing=[str(entry), str(target)]))


def batch_frame(raw):
    return int(run_checker(TIMED, ["batch-frame"], [raw]))


def frame_controls(raw):
    return json.loads(run_checker(TIMED, ["frame-edits"], [raw]))


def signed(x, width):
    return x - (1 << width) if x >> (width - 1) else x


def lift(raw):
    return tuple(json.loads(run_checker(WALK, ["baseline"], [raw])))


def generated(family, raw, template, *observations):
    source = Path(__file__).with_name(template).read_bytes()
    header, code = run_checker(WALK, ["emit-"+family], [raw, source, *observations]).split(b"\n", 1)
    return code.decode(), json.loads(header)


def module(raw):
    code, (_, _, stats) = generated("baseline", raw, "Linked.lean.in")
    return code, stats


def batch_module(mode, raw, filename, *trees):
    template = Path(__file__).with_name(filename).read_bytes()
    inputs = [raw, template, *(tree.encode() for tree in trees)]
    row, source = run_checker("batch_controls", [mode], inputs).split(b"\n", 1)
    return source.decode(), json.loads(row)
