"""Read the initialized PE32+ sections and loader-written slots of the Windows fixtures."""

from dataclasses import dataclass
import struct


@dataclass
class Image:
    entry: int
    code: tuple[int, bytes]
    data: list[tuple[int, bytes]]
    # Preferred virtual address of a slot -> image pointer or Kernel32 import.
    pointers: dict[int, int | str]


MACHINES = {"x86_64": 0x8664, "aarch64": 0xAA64}
SECTIONS = ((b".text", 0x60000020), (b".rdata", 0x40000040),
            (b".data", 0xC0000040), (b".reloc", 0x42000040))
OUTPUT = {b"ExitProcess", b"GetStdHandle", b"WriteFile"}
INPUT = {b"ReadFile", b"GetLastError"}
WORKSPACE = {b"GetProcessHeap", b"HeapAlloc", b"HeapFree"}
IMPORTS = (OUTPUT, OUTPUT | INPUT, OUTPUT | WORKSPACE, OUTPUT | INPUT | WORKSPACE)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def span(data, offset, size):
    require(0 <= offset <= len(data) - size and size >= 0, "truncated PE record")
    return data[offset:offset + size]


def unpack(fmt, data, offset):
    return struct.unpack("<" + fmt, span(data, offset, struct.calcsize("<" + fmt)))


def parse(image: bytes, arch: str) -> Image:
    """Accept the four-section LLD console layout after Kamotsu verification."""
    nt, = unpack("I", image, 60)
    require(image[:2] == b"MZ" and nt >= 64 and image[nt:nt + 4] == b"PE\0\0", "bad PE signature")
    require(unpack("HHIIIHH", image, nt + 4) == (MACHINES.get(arch), len(SECTIONS), 0, 0, 0, 240, 0x22),
            "wrong PE machine or COFF layout")
    opt = span(image, nt + 24, 240)
    entry, = unpack("I", opt, 16)
    base, page, alignment = unpack("QII", opt, 24)
    extent, headers = unpack("II", opt, 56)
    require(unpack("H", opt, 0) == (0x20B,) and unpack("HH", opt, 68) == (3, 0x8160)
            and unpack("I", opt, 108) == (16,), "expected an ASLR and NX PE32+ console")
    # Val.binary in Windows.lean uses the first 64 KiB at this preferred base
    # when distinguishing an image address from the null pointer under ASLR.
    require((base, page, alignment) == (0x140000000, 4096, 512) and extent <= 65536,
            "bad PE base or alignment")
    table = nt + 24 + len(opt)
    require(headers % alignment == 0 and headers >= table + 40 * len(SECTIONS), "bad PE header size")
    end_file = end_memory = headers
    sections = []
    for i, (name, flags) in enumerate(SECTIONS):
        label, size, rva, raw, offset, attrs = unpack("8sIIII12xI", image, table + i * 40)
        require((label, attrs) == (name.ljust(8, b"\0"), flags), "unexpected section or permissions")
        require(0 < size <= raw and rva % page == 0 and rva >= end_memory and offset >= end_file
                and raw % alignment == offset % alignment == 0, "overlapping or unbacked PE section")
        sections.append((rva, span(image, offset, size)))
        end_file = offset + raw
        end_memory = rva + raw
    require(end_file == len(image) and end_memory <= extent < end_memory + page and extent % page == 0,
            "wrong file or image extent")
    (text, code), (ro, constants), (rw, variables), (reloc, blocks) = sections
    require(text <= entry < text + len(code) and (arch != "aarch64" or entry % 4 == 0),
            "entry outside executable instructions")

    dirs = list(struct.iter_unpack("<II", opt[112:]))
    require({i for i, d in enumerate(dirs) if d != (0, 0)} == {1, 5, 12}
            and dirs[5] == (reloc, len(blocks)), "unsupported loader directories")
    imports, size = dirs[1]
    iat, length = dirs[12]
    # Track every byte used for loader metadata. Relocation writes cannot alias
    # any part of an import, including the terminating null thunk.
    occupied = set()

    def claim(rva, size, start=ro, section=constants):
        data = span(section, rva - start, size)
        region = range(rva, rva + size)
        require(occupied.isdisjoint(region), "overlapping PE loader records")
        occupied.update(region)
        return data

    def name_at(rva, skip=0):
        require(ro <= rva < ro + len(constants), "bad import name RVA")
        end = constants.index(b"\0", rva - ro + skip)
        return claim(rva, ro + end + 1 - rva)[skip:-1]

    require(size == 40 and any(length == 8 * (len(group) + 1) for group in IMPORTS),
            "unexpected PE import extent")
    row = claim(imports, size)
    lookup, stamp, forward, dll, slots = unpack("5I", row, 0)
    require(row[20:] == bytes(20) and stamp == forward == 0 and slots == iat
            and iat % 8 == lookup % 8 == 0 and name_at(dll).lower() == b"kernel32.dll",
            "expected one unbound Kernel32 descriptor")
    thunks = claim(iat, length)
    require(thunks == claim(lookup, length) and thunks[-8:] == bytes(8), "invalid import thunks")
    names = [name_at(rva, 2) for rva, in struct.iter_unpack("<Q", thunks[:-8])]
    require(len(names) == len(set(names)) and set(names) in IMPORTS, "unexpected Kernel32 imports")
    pointers = {base + iat + i * 8: name.decode("ascii") for i, name in enumerate(names)}

    pos = 0
    while pos < len(blocks):
        start, length = unpack("II", blocks, pos)
        require(start % page == 0 and length >= 12 and length % 4 == 0, "invalid relocation block")
        block = span(blocks, pos, length)
        for offset in range(8, length, 2):
            item, = unpack("H", block, offset)
            if item == 0 and offset == length - 2:  # IMAGE_REL_BASED_ABSOLUTE padding
                continue
            slot = start + (item & 4095)
            require(item >> 12 == 10 and slot % 8 == 0, "expected an aligned DIR64 relocation")
            data = claim(slot, 8) if slot < rw else claim(slot, 8, rw, variables)
            ptr = int.from_bytes(data, "little")
            require(any(base + r <= ptr < base + r + len(b) for r, b in sections[:3]),
                    "relocation points outside loaded bytes")
            pointers[base + slot] = ptr
        pos += length
    return Image(base + entry, (base + text, code), [(base + ro, constants), (base + rw, variables)], pointers)
