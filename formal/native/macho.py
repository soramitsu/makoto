"""Expose the Makoto image reader's checked byte ranges to proof workers."""

from collections import Counter, defaultdict
from dataclasses import dataclass
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

if __package__:
    from .core_binding import checker_path, encoded, run_checker
else:
    from core_binding import checker_path, encoded, run_checker


HERE = Path(__file__).resolve().parent
PIN = HERE.parent / "lean"


def signed(value, width):
    return value - (1 << width) if value >> (width - 1) else value


def words(data):
    return [word for (word,) in struct.iter_unpack("<I", data)]


def bound_pointer(pc, adrp, ldr):
    request = dict(pc=pc, code=[adrp, ldr], reg=16)
    return int(run_checker("text_object", ["got"], [encoded(request)]))


def linkage(image):
    table = json.loads(run_checker("image", ["linkage"], [image.data]))
    return dict(table["imports"]), set(table["probes"])


def annotate(start, insns, entries, imports, probes):
    """Transport one linked or deliberately mutated routine to the stack checker."""
    request = dict(start=start, starts=sorted(entries), imports=sorted(imports.items()), probes=sorted(probes))
    code = struct.pack(f"<{len(insns)}I", *insns)
    depths, counts = json.loads(run_checker("linked_flow", ["one"], [encoded(request), code]))
    return depths, Counter(counts)


def literal(items, convert=str):
    return "#[" + ",".join(map(convert, items)) + "]"


def check_compression(image, core, out):
    return _check_linked("compression", image, core, out, b"invalid compression code")


def check_padding(image, core, out):
    return _check_linked("padding_effects", image, core, out, b"invalid SHA padding")


def check_initial(image, core, out):
    return _check_linked("initial_effects", image, core, out, b"invalid SHA constructor")


def check_update(image, core, out):
    return _check_linked("update_effects", image, core, out, b"invalid SHA update")


def check_final(image, core, out):
    return _check_linked("sha_wrappers", image, core, out, b"invalid SHA wrapper")


def observe_final(image, mode, entry, compressor, width, imports, site=None):
    """Keep the caller's program, symbol bindings and any changed instructions together."""
    start, code = entry
    index = run_checker("image", ["index"], [image.data])
    link = encoded(dict(imports=sorted(imports.items())))
    request = encoded(dict(start=start, compress=compressor, width=width, site=site))
    return run_checker("sha_wrappers", ["final-" + mode], [image.data, index, link, request, code])


def check_digest(image, core, out):
    return _check_linked("sha_wrappers", image, core, out, b"invalid SHA wrapper", digest=True)


SHA_TARGETS = {"sha2::finalize", "sha2::digest", "sha2::digest224",
               "sha512::finalize", "sha512::digest", "sha256::schema_hash"}


def _digest_inputs(image, core, imports):
    program = encoded(core)
    index = run_checker("image", ["index"], [image.data])
    link = encoded(dict(imports=sorted(imports.items())))
    ranges = run_checker("image", ["ranges"], [image.data, program])
    initial = run_checker("initial_effects", ["baselines"], [program])
    return [image.data, index, link, program, ranges, initial]


def observe_digest(image, core, mode, fid, start, code, imports, site, depth):
    inputs = _digest_inputs(image, core, imports)
    request = encoded(dict(fid=fid, start=start, site=site, depth=depth))
    return run_checker("sha_wrappers", ["digest-" + mode], [*inputs, request, code])


def observe_sha_domains(image, core):
    imports, _ = linkage(image)
    inputs = _digest_inputs(image, core, imports)
    try:
        rows, edges = json.loads(run_checker("sha_wrappers", ["digest-domains"], inputs))
    except ValueError as err:
        raise ValueError(str(err).splitlines()[0]) from err
    names = {pc: "::".join(core["fns"][fid]["name"][k] for k in ("module", "name"))
             for fid, pc, _, _ in json.loads(inputs[4])}
    incoming = {pc: (target, names[caller]) for pc, target, caller in edges}
    return rows, incoming, names


def check_sha_tests(image, core, out, available):
    return _check_linked("sha_wrappers", image, core, out, b"invalid SHA wrapper", available=available)


def observe_fixture(image, core, mode, fid, start, code, imports, *, site=None, depth=0):
    """Observe one caller, including an optional edited body at the same address."""
    program = encoded(core)
    index = run_checker("image", ["index"], [image.data])
    link = encoded(dict(imports=sorted(imports.items())))
    ranges = run_checker("image", ["ranges"], [image.data, program])
    request = encoded(dict(fid=fid, start=start, site=site, depth=depth))
    try:
        return run_checker("sha_wrappers", ["fixture-" + mode],
                           [image.data, index, link, program, ranges, request, code])
    except ValueError as err:
        # The domain controls require the exact failed argument check.
        raise ValueError(str(err).splitlines()[0]) from err


def checked_worker(family, image, core, out):
    """Pass the interpreter's exact input snapshots to a checked proof worker."""
    with tempfile.TemporaryDirectory(prefix="checked-inputs-") as work:
        binary, program = Path(work) / "image", Path(work) / "core"
        binary.write_bytes(image.data)
        program.write_bytes(encoded(core))
        env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")))
        cmd = ["sh", HERE / "checked_workers/replay.sh", family, binary, program, out]
        return json.loads(subprocess.check_output(cmd, env=env))


def _check_linked(package, image, core, out, rejection, *, available=None, digest=False):
    """Run the native linked checker on the caller's exact in-memory inputs."""
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")))
    env["MAKOTO_" + package.upper()] = str(checker_path(package))
    if package in ("update_effects", "sha_wrappers"):
        env["MAKOTO_CORE_TABLES"] = str(checker_path("core_tables"))
    with tempfile.TemporaryDirectory(prefix=package + "-view-") as work:
        binary, program = Path(work) / "image", Path(work) / "core"
        binary.write_bytes(image.data)
        program.write_bytes(encoded(core))
        args = [binary, program]
        if digest:
            env["MAKOTO_INITIAL_EFFECTS"] = str(checker_path("initial_effects"))
            args = ["--digest", binary, program]
        if available is not None:
            approvals = Path(work) / "available"
            approvals.write_bytes(encoded(sorted(available)))
            args = ["--tests", binary, program, approvals]
        replay = subprocess.run(["sh", HERE / package / "check.sh", *args, out],
                                capture_output=True, env=env)
        if replay.returncode == 1 and rejection in replay.stderr:
            raise ValueError(replay.stderr.decode().splitlines()[0])
        replay.check_returncode()
        return json.loads(replay.stdout)


def check_flow(image, build):
    """Publish the native Flow report only after the Lean batches pass."""
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               MAKOTO_LINKED_FLOW=str(checker_path("linked_flow")))
    with tempfile.TemporaryDirectory(prefix="flow-view-") as work:
        output = Path(work) / "report.json"
        subprocess.run(["sh", HERE / "flow.sh", "--image", image, "--output", output, "--build", build],
                       check=True, env=env)
        report = json.loads(output.read_bytes())
    report["imports"] = {int(pc): name for pc, name in report["imports"].items()}
    return report


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def span(data, start, length):
    require(0 <= start <= len(data) and 0 <= length <= len(data) - start, "range outside file")
    return memoryview(data)[start : start + length]


def unpack(fmt, data, start=0):
    return struct.unpack("<" + fmt, span(data, start, struct.calcsize("<" + fmt)))


@dataclass(frozen=True)
class Section:
    segment: str
    name: str
    addr: int
    size: int
    offset: int
    backed: bool


def load_layout(image, mode):
    """Resolve names by offset against exactly the buffer sent to Makoto."""
    data = image.data
    rows = json.loads(run_checker("image", [mode], [data]))

    def name(pos):
        return data[pos:pos + 16].partition(b"\0")[0].decode("ascii")

    image.segments = [(name(pos), *fields) for pos, *fields in rows["segments"]]
    image.sections = [
        Section(image.segments[seg][0], name(pos), addr, size, off, bool(backed))
        for seg, pos, addr, size, off, backed in rows["sections"]
    ]
    image.text = image.sections[rows["text"]]
    return rows


class Image:
    def __init__(self, path):
        self.data = Path(path).read_bytes()
        rows = load_layout(self, "index")
        self.dylibs = [self.data[a:b].decode() for a, b in rows["dylibs"]]
        self.rebases = {p[0] for p in rows["patches"] if len(p) == 1}
        self.bind_names = {
            row[0]: (self.data[row[1]:row[2]].decode(), row[3], row[4])
            for row in rows["patches"] if len(row) == 5
        }
        self.bindings = set(self.bind_names)
        self.patches = self.rebases | self.bindings
        a, b = rows["exports"]
        self.exports = self.data[a:b]
        self._symbols = defaultdict(list)
        for a, b, addr, sec in rows["symbols"]:
            name = self.data[a:b].decode("utf-8", errors="surrogateescape")
            self._symbols[name].append((addr, self.sections[sec]))
        self.data_in_code = [tuple(r) for r in rows["data_in_code"]]
        self._functions = rows["functions"]
        self._ranges = {pc: bounds for pc, *bounds in self._functions}
        self.starts = list(self._ranges)

    def _segment_named(self, name):
        rows = [s for s in self.segments if s[0] == name]
        require(len(rows) == 1, "ambiguous or missing segment " + name)
        return rows[0]

    def _section(self, segment, name):
        rows = [s for s in self.sections if (s.segment, s.name) == (segment, name)]
        require(len(rows) == 1, "ambiguous or missing section " + name)
        return rows[0]

    def export_address(self, name):
        return json.loads(run_checker("image", ["export"], [self.data], trailing=[name]))

    def address(self, name):
        syms = self._symbols.get(name, ())
        require(len(syms) == 1, "missing or ambiguous symbol " + name)
        return syms[0][0]

    def read(self, address, size):
        """Require immutable, file-backed text or constants with no runtime fixups."""
        seg = self._segment_named("__TEXT")
        require(
            size >= 0 and seg[1] <= address <= address + size <= seg[1] + seg[4],
            "read outside immutable __TEXT",
        )
        return bytes(span(self.data, seg[3] + address - seg[1], size))

    def symbol(self, name):
        addr = self.address(name)
        require(self._symbols[name][0][1] == self.text, "not an instruction symbol")
        return addr, self._function_bytes(addr)

    def _function_bytes(self, addr):
        require(addr in self._ranges, "address is not a function start")
        bounds = self._ranges[addr]
        require(bounds, "data-in-code or unmapped bytes in selected function")
        return bytes(span(self.data, *bounds))

    def function(self, address):
        names = [k for k, rows in self._symbols.items() if rows == [(address, self.text)]]
        require(len(names) == 1, "ambiguous or missing function name")
        return names[0], self._function_bytes(address)

    def _entry_addresses(self, core):
        """Bind each Core index to the actual publicly retained ABI pointer."""
        # This projection is also accepted by the standalone entries command
        # on a complete Core file. No source names select native addresses.
        functions = [{"intrinsic": fn["intrinsic"]} for fn in core["fns"]]
        return json.loads(run_checker("image", ["entries"], [self.data, encoded({"fns": functions})]))

    def core_entries(self, core):
        return {i: (addr, self._function_bytes(addr)) for i, addr in self._entry_addresses(core)}

    def entry_metadata(self, core):
        """Pass retained slots and their checked file ranges to the control generator."""
        return {
            "fns": [fn["name"] for fn in core["fns"]],
            "entries": [[i, pc, *self._ranges[pc]] for i, pc in self._entry_addresses(core)],
        }

    def text_symbols(self):
        """Keep aliases at the same address so the helper checker can reject them."""
        return [[pc, name] for name, rows in self._symbols.items() if len(rows) == 1
                for pc, section in rows if section == self.text]

    def instruction_symbols(self):
        """Expose unique text symbols with file-backed function ranges."""
        return [[name, *self._ranges[pc]] for name, rows in self._symbols.items()
                if len(rows) == 1 for pc, section in rows
                if section == self.text and self._ranges.get(pc)]

    def controls(self, family, metadata, *, checker="image_controls"):
        """Yield one independent change at a time, always from the original bytes."""
        doc = encoded(metadata)
        index = 0
        while True:
            out = run_checker(checker, [family], [doc, self.data], trailing=[str(index)])
            header, data = out.split(b"\n", 1)
            control = json.loads(header)
            require(len(data) == len(self.data), "invalid control image length")
            yield control, data
            if control["last"]:
                return
            index += 1


def inventory_packet(image, core, results):
    """Pass the image reader's index and checker observations to Makoto."""
    inputs = {
        "functions": image._functions,
        "bound": image._entry_addresses(core),
        "fns": [fn["name"] if fn["intrinsic"] is None else None for fn in core["fns"]],
        "labels": list(results),
        "groups": [list(rows) for rows in results.values()],
    }
    return encoded(inputs)


def proof_inventory(image, core, results):
    packet = inventory_packet(image, core, results)
    evidence, calls = json.loads(run_checker("inventory", ["linked"], [packet, image.data]))
    return evidence, calls
