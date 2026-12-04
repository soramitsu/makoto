"""Read final, unslid AArch64 instructions and constants from a linked Mach-O."""

from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import struct


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def span(data, start, length):
    require(0 <= start <= len(data) and 0 <= length <= len(data) - start, "range outside file")
    return memoryview(data)[start : start + length]


def unpack(fmt, data, start=0):
    return struct.unpack("<" + fmt, span(data, start, struct.calcsize("<" + fmt)))


def uleb(data, pos):
    value = 0
    for shift in range(0, 64, 7):
        require(pos < len(data), "truncated LEB")
        byte = data[pos]
        pos += 1
        value |= (byte & 127) << shift
        if byte < 128:
            require(value < 2**64, "LEB overflow")
            return value, pos
    raise ValueError("oversized LEB")


def name16(raw):
    return raw.split(b"\0", 1)[0].decode("ascii")


@dataclass(frozen=True)
class Section:
    segment: str
    name: str
    addr: int
    size: int
    offset: int
    backed: bool


class Image:
    def __init__(self, path):
        self.data = Path(path).read_bytes()
        magic, cpu, sub, kind, count, cmdbytes, _, _ = unpack("8I", self.data)
        require(
            (magic, cpu, sub & 0xFFFFFF) == (0xFEEDFACF, 0x100000C, 0) and kind in (2, 6),
            "expected a linked arm64 executable or dylib",
        )
        cmds = span(self.data, 32, cmdbytes)
        self.segments = []
        self.sections = []
        by_cmd = defaultdict(list)
        pos = 0
        for _ in range(count):
            code, size = unpack("II", cmds, pos)
            require(size >= 8 and size % 8 == 0, "invalid load command length")
            cmd = span(cmds, pos, size)
            if code == 0x19:
                self._segment(cmd)
            else:
                by_cmd[code].append(cmd)
            pos += size
        require(pos == len(cmds), "unused load command bytes")
        for ranges in (
            [(s[1], s[1] + s[2]) for s in self.segments if s[2]],
            [(s[3], s[3] + s[4]) for s in self.segments if s[4]],
            [(s.addr, s.addr + s.size) for s in self.sections if s.size],
        ):
            ranges.sort()
            require(all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:])), "overlapping image ranges")
        text = self._section("__TEXT", "__text")
        self.text = text
        textseg = self._segment_named("__TEXT")
        require(textseg[6] == 5 and textseg[5] == 5, "expected read/execute text")

        def one(code):
            cmds = by_cmd[code]
            require(len(cmds) == 1, f"missing or duplicate load command {code:#x}")
            return cmds[0]

        def blob(cmd):
            off, size = unpack("II", cmd, 8)
            return span(self.data, off, size)

        self.dylibs = []
        for code in (0xC, 0x80000018, 0x8000001F, 0x80000023):
            for cmd in by_cmd[code]:
                (ix,) = unpack("I", cmd, 8)
                require(24 <= ix < len(cmd), "invalid dylib name offset")
                self.dylibs.append(bytes(cmd[ix:]).split(b"\0", 1)[0].decode())
        self.rebases = set()
        self.bindings = set()
        self.patches = set()
        require(not by_cmd[0x80000034], "chained fixups require a different image reader")
        require(not by_cmd[0x21] and not by_cmd[0x2C], "encrypted images are unsupported")
        dysym = one(0xB)
        require(
            unpack("I", dysym, 68)[0] == 0 and unpack("I", dysym, 76)[0] == 0,
            "unsupported dynamic relocations",
        )
        dyld = one(0x80000022)
        self.bind_names = {}
        self._classic(dyld)
        self.exports = bytes(span(self.data, *unpack("II", dyld, 40)))
        self.starts = []
        stream = blob(one(0x26))
        pc = textseg[1]
        pos = 0
        while pos < len(stream):
            delta, pos = uleb(stream, pos)
            if delta == 0:
                require(not any(stream[pos:]), "data after function-start terminator")
                break
            pc += delta
            require(pc % 4 == 0 and text.addr <= pc < text.addr + text.size, "function outside text")
            self.starts.append(pc)
        self._symbols = defaultdict(list)
        so, n, stroff, strsize = unpack("4I", one(2), 8)
        syms = span(self.data, so, n * 16)
        strings = bytes(span(self.data, stroff, strsize))
        for ix, typ, sect, _, value in struct.iter_unpack("<IBBHQ", syms):
            if typ & 0xE0 or typ & 0xE != 0xE:
                continue
            require(1 <= sect <= len(self.sections), "symbol has invalid section")
            end = strings.find(b"\0", ix)
            require(end >= ix, "unterminated symbol")
            symbol = strings[ix:end].decode("utf-8", errors="surrogateescape")
            s = self.sections[sect - 1]
            if symbol == "__mh_execute_header" and value == textseg[1] and kind == 2:
                continue  # ld assigns the synthetic header symbol to section 1
            require(s.addr <= value <= s.addr + s.size, "symbol outside its section: " + symbol)
            self._symbols[symbol].append((value, s))
        self.data_in_code = []
        if by_cmd[0x29]:
            for off, size, _ in struct.iter_unpack("<IHH", blob(one(0x29))):
                self.data_in_code.append((off, off + size))

    def _segment(self, cmd):
        raw, a, n, f, m, maxprot, prot, count, _ = unpack("16s4Q4I", cmd, 8)
        name = name16(raw)
        require(len(cmd) == 72 + 80 * count and a + n <= 2**64 and m <= n, "invalid segment")
        span(self.data, f, m)
        require(all(s[0] != name for s in self.segments), "duplicate segment")
        self.segments.append((name, a, n, f, m, maxprot, prot))
        for i in range(count):
            sn, sg, addr, size, off, _, _, nreloc, flags, _, _, _ = unpack("16s16s2Q8I", cmd, 72 + 80 * i)
            require(name16(sg) == name and a <= addr <= addr + size <= a + n, "invalid section")
            require(nreloc == 0, "section contains unresolved relocations")
            backed = flags & 255 not in (1, 12, 18)
            if backed and size:
                require(off == f + addr - a and off + size <= f + m, "section outside its file mapping")
            self.sections.append(Section(name, name16(sn), addr, size, off, backed))

    def _segment_named(self, name):
        rows = [s for s in self.segments if s[0] == name]
        require(len(rows) == 1, "ambiguous or missing segment " + name)
        return rows[0]

    def _section(self, segment, name):
        rows = [s for s in self.sections if (s.segment, s.name) == (segment, name)]
        require(len(rows) == 1, "ambiguous or missing section " + name)
        return rows[0]

    def _classic(self, cmd):
        offsets = unpack("10I", cmd, 8)
        for k in range(4):  # rebase, bind, weak bind, lazy bind
            data = span(self.data, *offsets[2 * k : 2 * k + 2])
            p = 0
            seg = None
            offset = 0
            symbol = None
            ordinal = None
            addend = 0

            def patch(times, skip):
                nonlocal offset
                require(
                    seg is not None and seg[6] & 2 and seg[0] != "__TEXT", "dyld patch outside writable data"
                )
                require(times <= len(self.data) // 8, "excessive fixup count")
                for _ in range(times):
                    require(offset % 8 == 0 and offset + 8 <= seg[4], "fixup outside file-backed segment")
                    loc = seg[1] + offset
                    self.patches.add(loc)
                    if k == 0:
                        self.rebases.add(loc)
                    else:
                        self.bindings.add(loc)
                        require(symbol and loc not in self.bind_names, "missing or duplicate binding")
                        self.bind_names[loc] = (symbol, ordinal, addend)
                    offset += 8 + skip

            while p < len(data):
                byte = data[p]
                p += 1
                op, imm = byte >> 4, byte & 15
                if op == 0:
                    require(imm == 0, "invalid dyld terminator")
                    if k != 3:
                        require(not any(data[p:]), "data after dyld terminator")
                        break
                    seg, offset = None, 0
                elif op == (2 if k == 0 else 7):
                    require(imm < len(self.segments), "dyld segment index")
                    seg = self.segments[imm]
                    offset, p = uleb(data, p)
                elif op == (3 if k == 0 else 8):
                    skip, p = uleb(data, p)
                    offset += skip
                elif k == 0:
                    if op == 1:
                        require(imm == 1, "unsupported rebase type")
                    elif op == 4:
                        offset += imm * 8
                    elif op == 5:
                        patch(imm, 0)
                    elif op in (6, 7, 8):
                        num, p = uleb(data, p)
                        if op == 8:
                            skip, p = uleb(data, p)
                            patch(num, skip)
                        else:
                            patch(num if op == 6 else 1, num if op == 7 else 0)
                    else:
                        raise ValueError("unsupported rebase opcode")
                elif op == 1:
                    ordinal = imm
                elif op == 3:
                    ordinal = imm - 16 if imm else 0
                elif op == 2:
                    ordinal, p = uleb(data, p)
                elif op == 6:
                    addend, p = uleb(data, p)  # only zero addends are used as direct call targets
                elif op == 4:
                    end = bytes(data[p:]).find(b"\0")
                    require(end >= 0, "unterminated bind symbol")
                    symbol = bytes(data[p : p + end]).decode("utf-8")
                    p += end + 1
                elif op == 5:
                    require(imm == 1, "unsupported bind type")
                elif op == 9:
                    patch(1, 0)
                elif op == 10:
                    skip, p = uleb(data, p)
                    patch(1, skip)
                elif op == 11:
                    patch(1, imm * 8)
                elif op == 12:
                    count, p = uleb(data, p)
                    skip, p = uleb(data, p)
                    patch(count, skip)
                else:
                    raise ValueError("unsupported bind opcode")

    def export_address(self, name):
        """Resolve a regular, local export in the mapped image's export trie."""
        left = name.encode()
        node = 0
        seen = set()
        while node not in seen:
            seen.add(node)
            size, pos = uleb(self.exports, node)
            terminal = span(self.exports, pos, size)
            if not left:
                flags, pos = uleb(terminal, 0)
                require(flags == 0, "expected a regular local export")
                offset, pos = uleb(terminal, pos)
                require(pos == len(terminal), "extra export data")
                return self._segment_named("__TEXT")[1] + offset
            pos += size
            count = span(self.exports, pos, 1)[0]
            pos += 1
            matches = []
            for _ in range(count):
                end = self.exports.find(b"\0", pos)
                require(end > pos, "invalid export edge")
                edge = self.exports[pos:end]
                child, pos = uleb(self.exports, end + 1)
                if left.startswith(edge):
                    matches.append((child, left[len(edge) :]))
            require(len(matches) == 1, "ambiguous or missing export " + name)
            node, left = matches[0]
        raise ValueError("cycle in export trie")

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
        i = bisect_right(self.starts, addr)
        require(i and self.starts[i - 1] == addr, "address is not a function start")
        end = self.starts[i] if i < len(self.starts) else self.text.addr + self.text.size
        filepos = self.text.offset + addr - self.text.addr
        require(
            not any(a < filepos + end - addr and filepos < b for a, b in self.data_in_code),
            "data-in-code in selected function",
        )
        return self.read(addr, end - addr)

    def function(self, address):
        names = [k for k, rows in self._symbols.items() if rows == [(address, self.text)]]
        require(len(names) == 1, "ambiguous or missing function name")
        return names[0], self._function_bytes(address)

    def core_entries(self, core):
        """Bind each Core index to the actual publicly retained ABI pointer."""
        start = self.address("_makoto_core_entries")
        sec = self._section("__DATA_CONST", "__const")
        require(
            self.export_address("_makoto_core_entries") == start
            and self._symbols["_makoto_core_entries"][0][1] == sec
            and start + 8 * len(core["fns"]) <= sec.addr + sec.size,
            "invalid Core entry table",
        )
        result = {}
        for i, fn in enumerate(core["fns"]):
            loc = start + 8 * i
            (addr,) = unpack("Q", self.data, sec.offset + loc - sec.addr)
            if fn["intrinsic"] is not None:
                require(addr == 0 and loc not in self.patches, "intrinsic has a native entry")
            else:
                func = self.symbol(f"_mk_fn{i}")
                require(
                    loc in self.rebases and loc not in self.bindings and addr == func[0],
                    "Core entry pointer mismatch",
                )
                result[i] = func
        return result
