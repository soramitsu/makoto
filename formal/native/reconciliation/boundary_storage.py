"""Check the Apple ARM64 storage code of the bounded projection relink.

This is an exact instruction-pattern reader, including both reserve specializations,
all failure branches and the release loop unrolled by rustc. It checks the stub
instructions and import metadata. Runtime symbol resolution, allocator contracts,
the Rust ABI, receipt initialization and memory separation remain assumptions.
Push growth is checked only through the call targets. It is unreachable given
the established spare capacity before each push.
"""
import struct

if __package__:
    from . import capture_code as code
else:
    import capture_code as code

require = code.require
_add, _pair, _mem = code._add, code._pair, code._memory
CRATE = "CseZB7EzNwQQN_14projection_run"
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
IMPORTS = {
    "_free": (0x10003e4ec, 0x100054100),
    "_malloc": (0x10003e51c, 0x100054120),
    "_memcpy": (0x10003e534, 0x100054130),
    "_posix_memalign": (0x10003e594, 0x100054170),
    "_realloc": (0x10003e648, 0x1000541e8),
}


def _mov(dest, src):
    return 0xaa0003e0 | src << 16 | dest


def _imm(dest, value):
    return 0x52800000 | value << 5 | dest


def _ldur(dest, base, offset, size=8):
    op = {4: 0xb8400000, 8: 0xf8400000, 16: 0x3cc00000}[size]
    return op | (offset & 511) << 12 | base << 5 | dest


def _drop(r, calls):
    """Free only nonempty capacities. The final free is a tail call."""
    r.need(0xa9be4ff4, _pair(29, 30, 31, 16), _add(29, 31, 16), _mov(19, 0))
    restore = (_pair(29, 30, 31, 16, load=True), 0xa8c24ff4)
    frees = []
    for col in range(8):
        r.need(_mem(8, 19 if col else 0, 24 * col))
        tail = col == 7
        r.edge(r.i + (5 if tail else 3), 0xb4000008)  # CBZ X8
        r.need(_mem(0, 19, 24 * col + 8))
        if tail:
            r.need(*restore)
        frees.append(r.i)
        r.jump(calls["_free"], 0x14000000 if tail else 0x94000000)
    r.need(*restore, 0xd65f03c0)
    return {"frees": frees}


def _push(r, calls):
    """Check the eight length guards, stores, length updates and cold calls."""
    r.need(0xa9bc5ff8, _pair(22, 21, 31, 16), _pair(20, 19, 31, 32),
           _pair(29, 30, 31, 48), _add(29, 31, 48), _mov(20, 1), _mov(19, 0))
    fields, pushes = [], []

    def field(name, reg, offset, size=8):
        fields.append({"pc": r.i, "name": name, "offset": offset, "size": size})
        if size == 4:
            r.need(0xb9400000 | (offset // 4) << 10 | 20 << 5 | reg)
        else:
            r.need(_mem(reg, 1 if name == "kind" else 20, offset, size=size))

    def store(col, index, value):
        op = 0x38206800 if WIDTHS[col] == 1 else 0xf8207800
        r.need(_mem(8, 19, 24 * col + 8), op | index << 16 | 8 << 5 | value,
               _add(8, index, 1), _mem(8, 19, 24 * col + 16, load=False))

    def push(col, index, value):
        base = 19 if col else 0
        r.need(_mem(index, base, 24 * col + 16), _mem(8, base, 24 * col),
               0xeb08001f | index << 5)
        grow = 97 + 3 * col if col < 7 else 140
        r.edge(grow, 0x54000000)  # B.EQ when len == cap
        pushes.append({"column": col, "grow": grow + 1, "store": r.i + 1})
        store(col, index, value)

    def grow(col):
        r.need(_add(0, 19, 24 * col) if col else _mov(0, 19))
        r.jump(calls["grow_byte" if WIDTHS[col] == 1 else "grow_word"])
        if col == 6:  # cold path duplicates the assessed_fee store
            pushes[col]["cold_store"] = r.i + 1
            store(col, 22, 23)
            r.edge(76, 0x35000015)
        else:
            r.edge(pushes[col]["store"] - 1)

    for c, name in enumerate(("kind", "scheduled", "collected", "waived", "count")):
        field(name, 22, 120 if not c else 80 + 8 * c, WIDTHS[c])
        push(c, 21, 22)
    field("assessment", 21, 16, 4)
    for c, name in enumerate(("assessed_count", "assessed_fee"), 5):
        field(name, 8, 48 + (c - 5) * 8)
        r.need(0x710002bf, 0x9a9f1117)  # CSEL X23,X8,XZR,NE
        push(c, 22, 23)
    r.edge(122, 0x34000015)  # missing assessment
    for i, name in enumerate(("account", "month", "revision")):
        field("assessment_" + name, 8, 24 + i * 8)
        field(name, 9, 64 + i * 8)
        if i < 2:
            r.need(0xeb09011f)
            r.edge(95, 0x54000001)  # mismatch with assessment present
    field("hash", 10, 121, 1)
    field("effective", 11, 0, 1)
    # hash | effective << 2 | (matching revision ? 8 : 0) | 2
    r.need(0x2a0b094a, 0xeb09011f, _imm(8, 8), 0x1a9f0108, 0x2a080148, 0x321f0114)
    r.edge(127)
    r.need(_imm(8, 2))
    r.edge(123)
    for c in range(7):
        grow(c)
    r.need(_imm(8, 0))
    field("hash", 9, 121, 1)
    r.need(0x2a090108)
    field("effective", 9, 0, 1)
    r.need(0x2a090914)
    push(7, 21, 20)
    r.need(_pair(29, 30, 31, 48, load=True), _pair(20, 19, 31, 32, load=True),
           _pair(22, 21, 31, 16, load=True), 0xa8c45ff8, 0xd65f03c0)
    grow(7)
    return {"fields": fields, "pushes": pushes}


def _reserve(r, calls):
    """Out-of-line try_reserve_exact for count, with no stores on failure."""
    r.need(_mov(8, 1), _mem(1, 0, 0), 0xcb080029, 0xeb09005f)
    r.edge(16, 0x54000009)  # B.LS when requested <= capacity - length
    r.need(0xd10103ff, _pair(20, 19, 31, 32), _pair(29, 30, 31, 48),
           _add(29, 31, 48), 0xab080053)
    r.edge(18, 0x54000003)  # B.LO on no carry
    r.need(0xd2800000, _pair(29, 30, 31, 48, load=True), _pair(20, 19, 31, 32, load=True),
           _add(31, 31, 64), 0xd65f03c0, 0x92800000, 0xd65f03c0)
    r.need(_mov(5, 4), _mov(4, 3), _mov(20, 0), _mem(2, 0, 8), _add(0, 31, 8), _mov(3, 19))
    r.jump(calls["finish_grow"])
    r.need(_mem(8, 31, 8), 0xf100051f)
    r.edge(30, 0x54000001)
    r.need(_pair(0, 1, 31, 16, load=True))
    r.edge(12)
    r.need(_mem(8, 31, 16), _pair(19, 8, 20, 0), 0x92800000)
    r.edge(12)
    return {"finish_grow": 24}


def _finish(r, calls):
    """Check size guards, allocator selection and both result layouts."""
    saves = [(24, 23), (22, 21), (20, 19), (29, 30)]
    r.need(0xd10143ff)
    for i, (a, b) in enumerate(saves, 1):
        r.need(_pair(a, b, 31, i * 16))
    # UMULH and MUL of element size X5 and new capacity X3. Reject
    # a nonzero high word or a low word larger than 2^63 - alignment.
    r.need(_add(29, 31, 64), _mov(19, 0), 0xd2800014, 0x9bc37caa,
           _imm(8, 1), _imm(9, 8), 0xeb0a03ff)
    r.edge(78, 0x54000001)
    r.need(0x9b037caa, 0xd2f0000b, 0xcb04016b, 0xeb0b015f)
    r.edge(78, 0x54000008)
    r.need(_mov(20, 10))
    r.edge(45, 0xb4000001)  # old capacity zero for scratch

    def aligned():
        r.need(_mem(31, 31, 8, load=False), _imm(8, 8), 0xf100209f, _mov(21, 4),
               0x9a888081, _add(0, 31, 8), _mov(2, 20))
        r.jump(calls["_posix_memalign"])
        r.edge(75, 0x35000000)

    r.need(0xeb0a009f)
    r.edge(60, 0x54000009)
    r.need(_mov(24, 1), _mov(23, 5), _mov(22, 2))
    aligned()
    r.need(_mem(8, 31, 8))
    r.edge(75, 0xb4000008)
    r.need(0x9b187ee2, _mov(21, 8), _mov(0, 8), _mov(1, 22))
    r.jump(calls["_memcpy"])
    r.need(_mov(0, 22))
    r.jump(calls["_free"])
    r.need(_mov(0, 21))
    r.edge(72)
    r.edge(66, 0xb4000014)  # zero-sized request
    r.need(0xeb0a009f)
    r.edge(68, 0x54000009)  # alignment <= bytes for positive scratch
    aligned()
    r.need(_mem(0, 31, 8))
    r.edge(72, 0xb5000000)
    r.edge(75)
    r.need(_mov(21, 4), _mov(0, 2), _mov(1, 20))
    r.jump(calls["_realloc"])
    r.edge(72, 0xb5000000)
    r.edge(75)
    r.need(_mov(0, 4))
    r.edge(72)
    r.need(_mov(21, 4), _mov(0, 20))
    r.jump(calls["_malloc"])
    r.edge(75, 0xb4000000)  # null returns error
    r.need(0xd2800008, _mem(0, 19, 8, load=False))
    r.edge(77)
    r.need(_mem(21, 19, 8, load=False), _imm(8, 1), _imm(9, 16),
           0xf8296a74, _mem(8, 19, 0, load=False))
    for i, (a, b) in reversed(list(enumerate(saves, 1))):
        r.need(_pair(a, b, 31, i * 16, load=True))
    r.need(_add(31, 31, 80), 0xd65f03c0)
    return {"malloc": 70, "null_guard": 71}


def _scratch(r, calls):
    """Follow all eight fresh reservations, the common drop and the success copy."""
    reserves = []
    saves = [(28, 27), (22, 21), (20, 19), (29, 30)]
    r.need(0xd10483ff)
    for i, (a, b) in enumerate(saves):
        r.need(_pair(a, b, 31, 224 + i * 16))
    r.need(_add(29, 31, 272), _imm(8, 1))
    # SP+8 holds eight (capacity, pointer, length) headers, initially
    # zero capacity, aligned dangling pointer, zero length. FP-72 holds
    # the disjoint 24-byte finish_grow result immediately after them.
    empty = [reg for size in WIDTHS for reg in (31, 8 if size == 1 else 9, 31)]
    for i in range(0, len(empty), 2):
        if i == 2:
            r.need(0xd10123b4)  # X20 = FP - 72
        if i == 4:
            r.need(_imm(9, 8))
        r.need(_pair(empty[i], empty[i+1], 31, 8 + i * 8))
    # Zero request skips the first five reserves and reaches three
    # cap - len checks, each skipping its own finish_grow call.
    r.edge(28, 0xb5000001)
    r.need(0x92800008, 0xb100051f)
    r.edge(93, 0x54000000)
    r.need(0x9e670100, 0x4e181d20)  # pack try_reserve_exact error
    r.edge(149)

    def reserve(col, target="finish_grow"):
        reserves.append({"column": col, "size": WIDTHS[col], "call": r.i, "target": target})
        r.jump(calls[target])

    # X21 saves the caller's output, X19 the requested capacity.
    # X1 is the old capacity, X2 the dangling pointer, X3 the new
    # capacity, X4 and X5 the element alignment and size.
    for c, size in enumerate(WIDTHS[:4]):
        if c == 0:
            r.need(_mov(21, 0), 0xd10123a0, _mov(3, 1))
        else:
            r.need(_mov(3, 19), 0xd10123a0)
        r.need(0xd2800001, _imm(2, size))
        if c == 0:
            r.need(_mov(19, 3))
        r.need(_imm(4, size), _imm(5, size))
        reserve(c)
        if c == 3:
            r.need(_ldur(8, 29, -72, 4))
            r.need(0x37000008 | ((40 - r.i) & 0x3fff) << 5)  # TBNZ W8,#0
            r.need(_add(8, 31, 8), _ldur(9, 29, -64), _pair(19, 9, 31, 8 + 24 * c))
            continue
        r.need(_ldur(8, 29, -72), 0xf100051f)
        if c == 0:
            r.edge(43, 0x54000001)
            r.need(_ldur(0, 20, 8, 16), _mov(0, 21))
            r.edge(149)
        else:
            r.edge(40, 0x54000000)
        r.need(_ldur(8, 29, -64), _pair(19, 8, 31, 8 + 24 * c))

    r.need(_add(0, 8, 24 * 4), 0xd2800001, _mov(2, 19), _imm(3, 8), _imm(4, 8))
    reserve(4, "try_reserve_exact")
    r.need(_mov(8, 0), _mov(9, 1), _mov(1, 19), _mov(0, 21), 0xb100051f)
    r.edge(25, 0x54000001)  # success sentinel = -1

    for c, next_check in enumerate((117, 141, 174), 5):
        base = 8 + 24 * c
        r.need(_mem(9, 31, base + 16), _mem(8, 31, base), 0xcb09010a, 0xeb0a003f)
        r.edge(next_check, 0x54000009)
        r.need(0x6f00e400, 0xab090033)  # ADDS X19, X1, X9
        if c == 7:
            r.edge(160, 0x54000003)
            # All failures store the error and -1 capacity tag before
            # dropping the initialized local headers, including untouched ones.
            r.need(0x3c808000, 0x92800008, _mem(8, 0, 0, load=False), _add(0, 31, 8))
            r.jump(calls["drop"])
            for i, (a, b) in reversed(list(enumerate(saves))):
                r.need(_pair(a, b, 31, 224 + i * 16, load=True))
            r.need(_add(31, 31, 288), 0xd65f03c0)
        else:
            r.edge(149, 0x54000002)
            r.need(_mov(22, 1))
        r.need(_mov(21, 0), _mem(2, 31, base + 8), 0xd10123a0, _mov(1, 8),
               _mov(3, 19), _imm(4, WIDTHS[c]), _imm(5, WIDTHS[c]))
        reserve(c)
        r.need(_ldur(8, 29, -72), 0xf100051f)
        r.edge(40, 0x54000000)
        r.need(_ldur(8, 29, -64), _pair(19, 8, 31, base), _mov(0, 21))
        if c < 7:
            r.need(_mov(1, 22))

    copy = [128, 160, 64, 96, 0, 32]
    for off in copy:
        r.need(_ldur(0, 31, 8 + off, 16), _ldur(1, 31, 24 + off, 16),
               _pair(0, 1, 0, off, vector=True))
    r.edge(154)  # bypass drop after moving headers to the caller
    return {"reserves": reserves, "drop": 153, "copy": copy}


FUNCTIONS = {
    "scratch": (0x100007258, CRATE + "6corpus10projection7scratch", _scratch),
    "drop": (0x10000180c, CRATE + "6corpus3ffi7ColumnsEBG_", _drop),
    "push_row": (0x10000701c, CRATE + "6corpus8push_row", _push),
    "try_reserve_exact": (0x100001ab0, "11RawVecInner17try_reserve_exact" + CRATE, _reserve),
    "finish_grow": (0x100039da8, "11RawVecInner11finish_grow" + CRATE, _finish),
}


def _lazy_bindings(image):
    """Locate the lazy bind table already validated by macho.Image._classic."""
    pos = 32
    for _ in range(struct.unpack_from("<I", image.data, 16)[0]):
        cmd, size = struct.unpack_from("<II", image.data, pos)
        if cmd == 0x80000022:  # LC_DYLD_INFO_ONLY
            offset, length = struct.unpack_from("<II", image.data, pos + 32)
            return image.data[offset:offset + length]
        pos += size
    raise ValueError("missing storage binding table")


def _binder(image):
    """Bind the common lazy resolver, up to its external indirect jump."""
    section = image._section("__TEXT", "__stub_helper")
    require(section.backed and section.addr == 0x10003e6b4 and section.size == 864,
            "wrong storage resolver extent")
    require(image.dylibs == ["/usr/lib/libSystem.B.dylib"] and
            image.bind_names.get(0x100052470) == ("dyld_stub_binder", 1, 0),
            "wrong storage resolver binding")
    words = list(struct.unpack("<6I", image.read(section.addr, 24)))

    def read(candidate):
        r = code._Reader(section.addr, candidate)
        r.page(17, 0x100054be8)
        r.need(_add(17, 17, 0xbe8), 0xa9bf47f0)
        r.page(16, 0x100052470)
        r.need(_mem(16, 16, 0x470), 0xd61f0200)
        r.done()

    return {"start": section.addr, "words": words}, code._changes(words, read)


def _import(image, name, start, slot, table, resolver):
    section = image._section("__TEXT", "__stubs")
    require(section.backed and section.addr <= start and start + 12 <= section.addr + section.size
            and (start - section.addr) % 12 == 0, "bad storage stub location")
    pointers = image._section("__DATA", "__la_symbol_ptr")
    offset = slot - pointers.addr
    require(pointers.backed and 0 <= offset <= pointers.size - 8 and
            image.segments[3][:2] == ("__DATA", pointers.addr) and
            start - section.addr == 12 * (offset // 8), "wrong lazy pointer layout")
    require(slot in image.patches and slot in image.bindings and slot in image.rebases
            and image.bind_names.get(slot) == (name, 1, 0), "wrong storage import " + name)
    # Initially each lazy pointer is rebased to its own helper. LDR W16
    # picks up a table offset, then B reaches the common binder above.
    helper, = struct.unpack_from("<Q", image.data, pointers.offset + offset)
    require(helper == resolver + 24 + start - section.addr, "wrong initial lazy pointer")
    words = list(struct.unpack("<3I", image.read(start, 12)))
    words.extend(struct.unpack("<3I", image.read(helper, 12)))
    # SET_SEGMENT_AND_OFFSET_ULEB (segment 3, two-byte offset),
    # SET_DYLIB_ORDINAL_IMM 1, SET_SYMBOL, DO_BIND, DONE.
    require(128 <= offset < 16384, "unexpected storage binding offset")
    binding = bytes((0x73, 0x80 | (offset & 127), offset >> 7, 0x11, 0x40))
    binding += name.encode("ascii") + b"\0\x90\0"

    def read(candidate):
        r = code._Reader(start, candidate[:3])
        r.page(16, slot)
        r.need(_mem(16, 16, slot & 4095), 0xd61f0200)
        r.done()
        r = code._Reader(helper, candidate[3:])
        r.need(0x18000050)
        r.jump(resolver, 0x14000000)
        require(table.startswith(binding, r.word()), "wrong lazy binding " + name)
        r.done()

    return {"start": start, "slot": slot, "words": words[:3], "helper": helper,
            "helper_words": words[3:5], "binding_offset": words[5]}, code._changes(words, read)


def check(image):
    """Read one linked arm.Image. All site indices count words from the entry."""
    calls = {key: start for key, (start, _, _) in FUNCTIONS.items()}
    calls.update({name: start for name, (start, _) in IMPORTS.items()})
    calls["grow_byte"], _ = code._code(image, "6RawVechE8grow_oneB7_")
    calls["grow_word"], _ = code._code(image, "6RawVecyE8grow_one" + CRATE)
    require((calls["grow_byte"], calls["grow_word"]) == (0x10003a0f4, 0x100039d40),
            "unexpected grow targets")

    functions, imports, controls = {}, {}, {}
    table = _lazy_bindings(image)
    binder, controls["binder"] = _binder(image)
    for name, (stub, slot) in IMPORTS.items():
        imports[name], controls[name] = _import(image, name, stub, slot, table, binder["start"])
    for name, (entry, suffix, reader) in FUNCTIONS.items():
        start, words = code._code(image, suffix)
        require(start == entry, "wrong storage entry " + name)

        def read(candidate):
            r = code._Reader(start, candidate)
            sites = reader(r, calls)
            r.done()
            return sites

        functions[name] = {"start": start, "words": words, **read(words)}
        controls[name] = code._changes(words, read)
    return {"functions": functions, "imports": imports, "binder": binder, "rejected_bits": controls,
            "growth_targets": {"byte": calls["grow_byte"], "word": calls["grow_word"]}}
