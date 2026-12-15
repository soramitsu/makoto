#!/usr/bin/env python3
"""Read the Rust column builder and its handoff from the pinned ARM64 image.

All addresses below are unslid. The reader checks the actual instructions,
the table entries and the fixups used for arm zero. The allocator, selected
receipt values, clocks and intervening Rust calls are outside this reader.
The measured image and Rust sources are data only.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

if __package__:
    from . import delta_verify, driver
else:
    import delta_verify
    import driver

require = driver.require
ROWS = 1_000_000
SETUP = 0x1000039b4
DISPATCH = 0x100003bb0
VTABLE = 0x10005c3a0
SAVES = [(28, 27), (26, 25), (24, 23), (22, 21), (20, 19), (29, 30)]


def _code(image, suffix):
    start, data = driver.unique(image, suffix)
    require(not any(start - 8 < addr < start + len(data) for addr in image.patches),
            "fixup in function " + suffix)
    return start, list(struct.unpack(f"<{len(data) // 4}I", data))


def _add(dest, base, amount):
    return 0x91000000 | amount << 10 | base << 5 | dest


def _pair(first, second, base, distance, *, load=False, vector=False):
    size = 16 if vector else 8
    require(distance % size == 0 and 0 <= distance < size * 64, "pair offset")
    op = 0xad000000 if vector else 0xa9000000
    return op | load << 22 | distance // size << 15 | second << 10 | base << 5 | first


def _memory(reg, base, distance, *, load=True, size=8):
    require(distance % size == 0 and 0 <= distance < size * 4096, "memory offset")
    op = {1: 0x39000000, 8: 0xf9000000, 16: 0x3d800000}[size]
    return op | load << 22 | distance // size << 10 | base << 5 | reg


def _literal(reg, number):
    """MOVZ Wd followed by MOVK Wd, LSL #16."""
    return (0x52800000 | (number & 0xffff) << 5 | reg,
            0x72a00000 | number >> 16 << 5 | reg)


class _Reader:
    def __init__(self, start, words):
        self.start, self.words, self.i = start, words, 0

    def word(self):
        require(self.i < len(self.words), "truncated instruction stream")
        self.i += 1
        return self.words[self.i - 1]

    def need(self, *codes):
        for code in codes:
            if self.word() != code:
                raise ValueError(f"wrong instruction at {self.start:#x} word {self.i - 1}")

    def done(self):
        require(self.i == len(self.words), "trailing instructions")

    def jump(self, target, op=0x94000000):
        """Signed B or BL to a resolved symbol, or a fixed conditional edge."""
        pc = self.start + 4 * self.i
        word = self.word()
        width, shift = (26, 0) if op in (0x14000000, 0x94000000) else (19, 5)
        mask = (1 << width) - 1
        delta = driver.arm.signed((word >> shift) & mask, width)
        require(word & ~(mask << shift) == op and pc + delta * 4 == target, "changed branch")

    def edge(self, index, op=0x14000000):
        self.jump(self.start + 4 * index, op)

    def page(self, reg, target):
        pc = self.start + 4 * self.i
        word = self.word()
        imm = ((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3)
        require(word & 0x9f00001f == 0x90000000 | reg and
                (pc >> 12) + driver.arm.signed(imm, 21) == target >> 12, "changed ADRP")


def _growth(start, words, minimum, finish, error):
    """Match both specializations, including the capacity and error arms."""
    r = _Reader(start, words)
    r.need(0xd10103ff, 0xa9024ff4, 0xa9037bfd, _add(29, 31, 48), 0xaa0003f3)
    r.need(_pair(1, 2, 0, 0, load=True), 0xd37ff828,  # old capacity << 1
           0x52800009 | minimum << 5, 0xf100011f | minimum << 10,
           0x9a898114, _add(0, 31, 8), 0xaa1403e3)  # CSEL HI, pass maximum in x3
    r.jump(finish)
    r.need(_memory(8, 31, 8), 0xf100051f)
    r.edge(22, 0x54000000)  # allocation failure
    r.need(_memory(8, 31, 16), _pair(20, 8, 19, 0),
           0xa9437bfd, 0xa9424ff4, _add(31, 31, 64), 0xd65f03c0)
    r.need(_pair(0, 1, 31, 16, load=True))
    r.jump(error)
    r.done()


def _columns(start, words, byte, word):
    """Match the complete normal body and recover the receipt and vector sites."""
    r = _Reader(start, words)
    fields, pushes = [], []
    r.need(0xd10483ff)
    for i, (a, b) in enumerate(SAVES):
        r.need(_pair(a, b, 31, 192 + i * 16))
    r.need(_add(29, 31, 272), 0xaa0003f3, 0x52800028)
    # Eight empty headers (capacity, aligned dangling pointer, length).
    empty = [reg for c in range(8) for reg in (31, 8 if c in (0, 7) else 20, 31)]
    for i in range(0, len(empty), 2):
        if i == 4:
            r.need(0x52800114)  # w20 = 8
        r.need(_pair(empty[i], empty[i + 1], 31, i * 8))
    r.edge(155, 0xb4000002)  # empty input goes directly to the copy
    r.need(_add(21, 31, 0), 0x8b020848, 0xd37be916, _add(23, 1, 64))
    r.edge(36)

    def field(name, reg, offset, size=8):
        fields.append({"pc": r.i, "name": name, "offset": offset, "size": size})
        # The loop holds x23 at receipt address + 64. Negative fields
        # use a signed byte displacement, other fields a scaled offset.
        delta = offset - 64
        if delta < 0:
            op = {1: 0x38400000, 4: 0xb8400000, 8: 0xf8400000}[size]
            r.need(op | (delta & 511) << 12 | 23 << 5 | reg)
        else:
            r.need(_memory(reg, 23, delta, size=size))

    def full(c, index):
        r.need(_memory(index, 31, 24 * c + 16), _memory(8, 31, 24 * c),
               0xeb08001f | index << 5)

    def grow(c):
        r.need(_add(0, 21 if c else 31, 24 * c))
        r.jump(byte if c in (0, 7) else word)

    def push(c, index, value):
        r.need(_memory(8, 31, 24 * c + 8))
        store = 0x38206800 if c in (0, 7) else 0xf8207800
        site = r.i
        r.need(store | index << 16 | 8 << 5 | value, _add(8, index, 1),
               _memory(8, 31, 24 * c + 16, load=False))
        return site

    # Flags are written at the backedge, before advancing the receipt by 160.
    flags = push(7, 25, 24)
    r.need(_add(23, 23, 160), 0xf10282d6)
    r.edge(155, 0x54000000)
    for c, (name, pos) in enumerate((("kind", 120), ("scheduled", 88), ("collected", 96),
                                     ("waived", 104), ("count", 112),
                                     ("assessed_count", 48), ("assessed_fee", 56))):
        if c == 5:
            field("assessment", 24, 16, 4)
        if c < 5:
            field(name, 25, pos, 1 if not c else 8)
            index, value = 24, 25
        else:
            field(name, 8, pos)
            r.need(0x7100031f, 0x9a9f111a)  # CMP w24, #0 / CSEL x26,x8,xzr,ne
            index, value = 25, 26
        full(c, index)
        r.edge(r.i + 3, 0x54000001)
        grow(c)
        call = r.i - 1
        pushes.append({"column": c, "grow": call, "store": push(c, index, value)})

    r.edge(141, 0x34000018)  # missing assessment
    for i, name in enumerate(("account", "month", "revision")):
        field("assessment_" + name, 8, 24 + 8 * i)
        field(name, 9, 64 + 8 * i)
        if i < 2:
            r.need(0xeb09011f)
            r.edge(143, 0x54000001)  # assessment present, mismatch
    field("hash", 10, 121, 1)
    field("effective", 11, 0, 1)
    r.need(0x2a0b094a, 0xeb09011f, 0x1a9f0288, 0x2a080148, 0x321f0118)
    full(7, 25)
    r.edge(29, 0x54000001)
    r.edge(152)
    r.need(0x52800008)
    r.edge(144)
    r.need(0x52800048)
    field("hash", 9, 121, 1)
    r.need(0x2a090108)
    field("effective", 9, 0, 1)
    r.need(0x2a090918)
    full(7, 25)
    r.edge(29, 0x54000001)
    grow(7)
    pushes.append({"column": 7, "grow": r.i - 1, "store": flags})
    r.edge(29)

    copy = [128, 160, 64, 96, 0, 32]
    for distance in copy:
        r.need(_pair(0, 1, 31, distance, load=True, vector=True),
               _pair(0, 1, 19, distance, vector=True))
    for i, (a, b) in reversed(list(enumerate(SAVES))):
        r.need(_pair(a, b, 31, 192 + i * 16, load=True))
    r.need(_add(31, 31, 288), 0xd65f03c0)
    r.done()
    return fields, pushes, copy


def _setup(words, columns, prefix):
    """From the completed Vec<Receipt> to the three stack trait objects."""
    r = _Reader(SETUP, words)
    r.need(_pair(8, 22, 31, 152), _memory(8, 31, 168, load=False),
           _add(19, 31, 176), _add(0, 31, 176), 0xaa1603e1, *_literal(2, ROWS))
    r.jump(columns)
    r.need(_pair(1, 2, 31, 160, load=True), _add(0, 31, 368))
    r.jump(prefix)
    # Assume calls preserve x19, SP and the live columns. x19 = SP + 176.
    r.need(_pair(19, 19, 31, 472), _add(8, 31, 152), _memory(8, 31, 488, load=False))
    for arm in range(3):
        table = VTABLE + arm * 48
        slot = 496 + 16 * arm
        r.need(_add(8, 31, 472 + arm * 8))
        r.page(9, table)
        r.need(_add(9, 9, table & 4095))
        if arm:
            r.need(_memory(8, 31, slot, load=False), _memory(9, 31, slot + 8, load=False))
        else:
            r.need(_pair(8, 9, 31, slot))
    r.done()


def _dispatch(words):
    r = _Reader(DISPATCH, words)
    r.need(0xf1000b1f)  # CMP x24, #2
    r.jump(0x100004890, 0x54000008)  # B.HI
    r.need(_add(8, 31, 496), 0x8b181108,  # x8 = SP + 496 + 16 * arm
           _pair(0, 8, 8, 0, load=True), _memory(9, 8, 40),
           _add(8, 31, 1008), 0xd63f0120)
    r.done()


def _tables(image):
    section = image._section("__DATA_CONST", "__const")
    require(section.backed and section.addr <= VTABLE and VTABLE + 144 <= section.addr + section.size,
            "Rust vtables outside file-backed constants")
    entries = []
    for index, block in enumerate(("", "0", "1")):
        suffix = "_4main6corpus3runs" + block + "_0"
        once = suffix + "INtNtNtCsgtPOCBgevO_4core3ops8function6FnOnceuE9call_once6vtableBa_"
        shim, _ = _code(image, once)
        method, _ = _code(image, suffix + "B5_")
        addr = VTABLE + index * 48
        data = list(struct.unpack_from("<6Q", image.data, section.offset + addr - section.addr))
        require(data == [0, 8, 8, shim, method, method], "wrong Rust vtable")
        entries.append(data)
    inside = {loc for loc in image.patches if VTABLE - 8 < loc < VTABLE + 144}
    expected = {VTABLE + arm * 48 + i * 8 for arm in range(3) for i in (3, 4, 5)}
    require(inside == expected and inside <= image.rebases and not inside & image.bindings,
            "wrong Rust vtable fixups")
    return {"entries": entries, "rebases": sorted(inside)}


def _receipt_allocation(image, block):
    """Check the outer allocation, store widths, loop stride and count.

    This checks geometry only. The random draws, option payloads and
    initialized bits of individual rows remain an input to the model.
    """
    stub, got = 0x100048b3c, 0x100060128
    sect = image._section("__TEXT", "__stubs")
    require(sect.addr <= stub and stub + 12 <= sect.addr + sect.size, "receipt allocator stub")
    r = _Reader(stub, struct.unpack("<3I", image.read(stub, 12)))
    r.page(16, got)
    r.need(_memory(16, 16, got & 4095), 0xd61f0200)
    require(image.bind_names.get(got) == ("_malloc", 1, 0), "wrong allocator binding")
    r = _Reader(0x100003790, block(0x100003790, 5))
    r.need(*_literal(0, ROWS * 160))
    r.jump(stub)
    r.jump(0x1000049c8, 0xb4000000)
    r.need(0xaa0003f6)  # x22 receives the checked allocator result
    r = _Reader(0x1000037b8, block(0x1000037b8, 3))
    r.need(*_literal(8, ROWS), _add(10, 0, 122))
    r = _Reader(0x100003828, block(0x100003828, 3))
    r.need(*_literal(2, ROWS))
    r.jump(0x100003908, 0x14000000)

    r = _Reader(0x1000038bc, block(0x1000038bc, 19))
    offset = 0
    sites = []
    for reg, width in [(20, 8), (21, 8), (23, 8), (2, 16), (17, 8), (24, 8), (25, 8),
                       (2, 16), (17, 8), (6, 8), (7, 8), (4, 8), (5, 8), (19, 1), (19, 1)]:
        opcode = {1: 0x38000000, 8: 0xf8000000, 16: 0x3c800000}[width]
        r.need(opcode | ((offset - 122) & 511) << 12 | 10 << 5 | reg)
        sites.append([offset, width])
        offset += width
    require(offset == 122, "receipt fields")
    r.need(0xad5f97e4, 0xac851544, 0xf1000442)  # load 32 bytes, STP with postindex 160, SUBS x2,#1
    r.jump(SETUP, 0x54000000)
    # Preserve raw offsets 154..159 as padding, with no initialization claim.
    return {"bytes": ROWS * 160, "stride": 160, "stores": sites + [[122, 32]],
            "allocator_stub": stub, "allocator_slot": got}


def _orders(image, block):
    """Reconstruct six orders from the actual vector loads and stores."""
    start = 0x100003a40
    r = _Reader(start, block(start, 15))
    q, slots = {}, {}

    def load(reg, offset):
        addr = 0x10004a700 + offset
        r.page(8, addr)
        r.need(_memory(reg, 8, addr & 4095, size=16))
        q[reg] = image.read(addr, 16)

    def store(a, b, offset):
        r.need(_pair(a, b, 31, 688 + offset, vector=True))
        slots[offset] = q[a]
        slots[offset + 16] = q[b]

    load(0, 0)
    load(1, 16)
    store(0, 1, 0)
    load(2, 32)
    store(2, 2, 32)
    load(2, 48)
    store(2, 1, 64)
    store(1, 0, 96)
    load(0, 64)
    r.need(_memory(0, 31, 688 + 128, size=16, load=False))
    slots[128] = q[0]
    r.done()
    raw = b"".join(slots[i] for i in range(0, 144, 16))
    orders = [list(triple) for triple in struct.iter_unpack("<3Q", raw)]
    require(orders == [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]],
            "wrong trial order table")
    return orders


def _changes(words, read):
    """Edit operands before matching, independent of any digest checks."""
    read(words)
    changed = words.copy()
    for i, word in enumerate(words):
        for bit in range(32):
            changed[i] = word ^ (1 << bit)
            try:
                read(changed)
            except ValueError:
                continue
            raise ValueError(f"accepted changed word {i}, bit {bit}")
        changed[i] = word
    return len(words) * 32


def check(run: Path) -> dict:
    manifest = run / "manifest.json"
    require(not manifest.is_symlink() and manifest.is_file(), "missing pinned manifest")
    raw = manifest.read_bytes()
    pin = delta_verify.MANIFESTS["delta-run"]
    require(sha256(raw).hexdigest() == pin, "changed measured manifest")
    files = json.loads(raw)["files"]
    evidence = {}
    for name in ("main.rs", "selfcheck.rs", "oracles.rs", "timing.rs", "measure"):
        path = run / name
        require(not path.is_symlink() and path.is_file(), "missing measured file " + name)
        if name == "measure":
            image = driver.arm.Image(path)
            data = image.data
        else:
            data = path.read_bytes()
        evidence[name] = sha256(data).hexdigest()
        require(evidence[name] == files[name], "changed measured file " + name)

    controls, growth = {}, {}
    error, _ = _code(image, "_5alloc7raw_vec12handle_error")
    for key, ty, suffix, minimum in (("byte", "h", "B7_", 8), ("word", "d", "CshXqY3UYjyfD_4main", 4)):
        start, words = _code(image, "6RawVec" + ty + "E8grow_one" + suffix)
        finish, _ = _code(image, "11RawVecInner11finish_grow" + suffix)
        controls[key] = _changes(words, lambda w: _growth(start, w, minimum, finish, error))
        growth[key] = {"start": start, "words": words, "minimum": minimum, "finish": finish}

    start, full = _code(image, "_4main6corpus7columns")
    require(len(full) == 180, "wrong column builder extent")
    words = full[:175]  # exclude the five unwind words after RET
    byte, word = growth["byte"]["start"], growth["word"]["start"]
    fields, pushes, copy = _columns(start, words, byte, word)
    controls["columns"] = _changes(words, lambda w: _columns(start, w, byte, word))

    main, body = _code(image, "_4main4main")
    prefix, _ = _code(image, "_4main6corpus11prefix_sums")
    require(main == 0x100003650 and len(body) == 1564, "changed main extent")

    def block(addr, count):
        index = (addr - main) // 4
        require((addr - main) % 4 == 0 and 0 <= index <= len(body) - count, "bad main block")
        return body[index:index + count]

    setup = block(SETUP, 28)
    dispatch = block(DISPATCH, 8)
    controls["setup"] = _changes(setup, lambda w: _setup(w, start, prefix))
    controls["dispatch"] = _changes(dispatch, _dispatch)
    tables = _tables(image)
    handoff = {"start": main, "setup": setup, "dispatch": dispatch, "vtable": VTABLE,
               "method": tables["entries"][0][5], "return": DISPATCH + 4 * len(dispatch)}
    return {"manifest_sha256": pin, "files": evidence, "start": start, "words": words,
            "fields": fields, "pushes": pushes, "copy": copy, "growth": growth,
            "main": handoff, "vtables": tables, "rejected_bits": controls,
            "receipts": _receipt_allocation(image, block), "orders": _orders(image, block)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True, help="measured delta-run directory")
    print(json.dumps(check(parser.parse_args().run), indent=2, sort_keys=True))
