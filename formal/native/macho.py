"""Expose the Makoto image reader's checked byte ranges to proof workers."""

from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import struct

if __package__:
    from .core_binding import encoded, run_checker
else:
    from core_binding import encoded, run_checker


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
        self._ranges = {pc: bounds for pc, *bounds in rows["functions"]}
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

    def core_entries(self, core):
        """Bind each Core index to the actual publicly retained ABI pointer."""
        # This projection is also accepted by the standalone entries command
        # on a complete Core file. No source names select native addresses.
        functions = [{"intrinsic": fn["intrinsic"]} for fn in core["fns"]]
        rows = json.loads(run_checker("image", ["entries"], [self.data, encoded({"fns": functions})]))
        return {i: (addr, self._function_bytes(addr)) for i, addr in rows}
