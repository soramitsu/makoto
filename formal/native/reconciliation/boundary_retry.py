"""Read the refusal and retry in the exercise's Apple ARM64 check_case.

The cut after checked_record assumes the oracle's (k, code) in X22/W27,
rows at SP+0x68, n and width in X20/X21 and the opening in X23. Match
instructions from there to the ordinary return, including the intervening
Rust comparison and branches to assertion calls. This is a pattern check.
It does not establish oracle correctness, callee semantics, ABI preservation,
runtime coverage or the contents of the diagnostics. No binary is run.
"""
from hashlib import sha256

if __package__:
    from . import boundary_storage as storage, capture_code as code
else:
    import boundary_storage as storage
    import capture_code as code

require = code.require
_add, _pair, _mem = code._add, code._pair, code._memory
_mov, _imm = storage._mov, storage._imm
BASE = 0x100000000
START = 0x1f1c
CORPUS = storage.CRATE + "6corpus"
EQ, NE, HS, LO, HI = (0x54000000 | c for c in (0, 1, 2, 3, 8))
TOTALS, BEFORE, COLS, TEMP = 0x1a0, 0x280, 0x2e0, 0x3a0

# Every BL below must land on a unique function entry with this symbol.
TARGETS = {
    0x755c: CORPUS + "3ffi12record_batch",
    0x2d7c: CORPUS + "10ref_record",
    0x39ba0: "13assert_failedNtNtNt" + CORPUS + "3ffi6TotalsBL_EBR_",
    0x39be8: "13assert_failedTTjhETyoooyooEEBL_E" + storage.CRATE,
    0x39c30: "13assert_failedTjhEBL_E" + storage.CRATE,
    0x39c50: "13assert_failedTyoooyooEBL_E" + storage.CRATE,
    0x3a1dc: "9panicking18panic_bounds_check",
    0x3a214: "9panicking13assert_failedjjEB4_",
    0x3a304: "9panicking5panic",
    0x3a384: "6result13unwrap_failed",
    0x3a45c: "11panic_const23panic_const_div_by_zero",
}
for _key in ("scratch", "push_row", "drop"):
    _addr, _suffix, _ = storage.FUNCTIONS[_key]
    TARGETS[_addr - BASE] = _suffix


def _load(reg, offset):
    return _mem(reg, 31, offset)


def _store(reg, offset, size=8):
    return _mem(reg, 31, offset, load=False, size=size)


def _cmp(left, right):
    return 0xeb00001f | right << 16 | left << 5


class _Case(code._Reader):
    def branch(self, target, op=0x14000000):
        self.jump(BASE + target, op)

    def call(self, target):
        require(target in TARGETS, "unknown check_case callee")
        self.jump(BASE + target)

    def address(self, reg, target):
        self.page(reg, BASE + target)
        self.need(_add(reg, reg, target & 4095))

    def copy96(self, src, dest, base=31, limit=False):
        for offset in (32, 64, 0):
            self.need(_pair(0, 1, base, src + offset, load=True, vector=True))
            if offset == 0 and limit:
                self.need(_imm(8, 65534))
            self.need(_pair(0, 1, 31, dest + offset, vector=True))

    def scratch(self, length, failure):
        # X1 = min(length, width), using unsigned CSEL LO.
        self.need(_cmp(length, 21), 0x9a953001 | length << 5, _add(0, 31, TEMP))
        self.call(0x7258)
        self.need(_load(10, TEMP), _load(9, TEMP+8), _load(8, TEMP+16), 0xb100055f)
        self.branch(failure, EQ)  # -1 capacity tag
        first = failure == 0x2cc0
        src, dest = (19, 12) if first else (12, 13)
        if not first:
            self.need(_add(src, 31, TEMP))
        # Transfer all 192 header bytes, including the last length.
        for off in (136, 152, 168, 72, 88, 104, 120, 24, 40, 56):
            self.need(storage._ldur(0, src, off, 16))
            if off == 136:
                self.need(_add(dest, 31, COLS))
            self.need(0x3c800000 | off << 12 | dest << 5)
            if off == 168:
                self.need(_load(11, TEMP+184))
        for reg, off in ((10, 0), (9, 8), (11, 184), (8, 16)):
            self.need(_store(reg, COLS+off))

    def clear(self, lo, hi):
        for c in range(lo, hi):
            self.need(_store(31, COLS + 24*c + 16))

    def batch(self, target, refusal, count, mismatch):
        # Same columns, start=0 and kind.len as the end argument.
        retry = refusal == 0x29f8
        self.need(_load(3, COLS+16), _add(0, 31, 0x220 if target == 0x2d7c else TOTALS),
                  _add(1, 31, COLS), 0xd2800002)
        self.call(target)
        self.need(0xf81983a0 if retry else _store(0, BEFORE), 0x72001c3f)  # TST W1,#255
        self.branch(refusal, NE)
        self.need(_store(count, TEMP), _cmp(0, count))
        self.branch(mismatch, NE)


def _entry(r):
    r.need(0xa9ba6ffc)
    for i, (a, b) in enumerate(code.SAVES[1:], 1):
        r.need(_pair(a, b, 31, 16*i))
    r.need(_add(29, 31, 80), 0xd11203ff, _store(31, 0),
           _mov(28, 4), _mov(23, 3), _mov(21, 2), _mov(20, 1), _store(0, 0x68))


def _initial(r):
    r.need(_load(28, 0x60), 0xd10006b9, _add(19, 31, TEMP),
           _store(22, 0x190), _store(27, 0x198, 1))
    for reg, off in ((8, 0), (10, 16), (12, 32), (14, 64), (16, 48), (0, 80)):
        r.need(_pair(reg, reg+1, 23, off, load=True))
    for i, (a, b) in enumerate(((14, 9), (8, 11), (10, 13), (12, 15), (17, 16), (1, 0))):
        r.need(_pair(a, b, 31, TOTALS + 16*i))
    r.need(_imm(8, 65534), _store(31, 0x200), _cmp(25, 8))
    r.branch(0x2444, HI)
    r.scratch(20, 0x2cc0)
    r.branch(0x2454, 0xb4000014)  # CBZ X20
    r.need(_store(22, 0x58), 0xd2800013, 0xd2800016, _imm(28, 160),
           0xcb160288, _cmp(8, 21), 0x9a95311a, 0x8b160358)
    r.clear(0, 6)
    r.need(_load(8, 0x68), 0x9b1c2261, _mov(8, 22))
    r.clear(6, 8)
    r.need(_cmp(8, 24))
    r.branch(0x2404, EQ)
    r.need(_store(8, TEMP), _cmp(19, 8))
    r.branch(0x29e0, NE)  # producer index must equal read
    r.need(_add(19, 19, 1), _store(19, 0x200), _add(25, 1, 160), _add(0, 31, COLS))
    r.call(0x701c)
    r.need(_mov(1, 25), _mov(8, 19))
    r.branch(0x23d0)
    r.batch(0x755c, 0x2464, 26, 0x2b8c)
    r.need(_mov(22, 24), _cmp(24, 20))
    r.branch(0x2394, LO)
    r.need(_imm(26, 0))
    r.branch(0x2474)
    for status, end in ((7, 0x2484), (0, 0x247c)):
        r.need(0xd2800013, 0xd2800018, _imm(26, status))
        r.branch(end)
    r.need(_cmp(0, 26))
    r.branch(0x2c70, HS)  # refusal must accept fewer than the batch length
    r.need(_mov(26, 1), 0x8b160018, _pair(22, 28, 31, 0x58, load=True),
           0xd10006b9, _add(0, 31, COLS))
    r.call(0x180c)


def _compare(r):
    r.need(_store(24, 0x208), _store(26, 0x210, 1))
    r.address(2, 0x50408)
    r.need(_add(1, 31, 0x190), _add(0, 31, 0x208), _cmp(24, 22))
    r.branch(0x2bb0, NE)
    r.need(0x6b3a037f)  # CMP W27,W26,UXTB
    r.branch(0x2bb0, NE)
    for i, reg in enumerate((1, 17, 15, 13, 11, 9)):
        r.need(_pair(reg, reg-1, 31, TOTALS + 16*i, load=True))
    for reg, off in ((0, 8), (17, 0), (16, 24), (15, 16), (14, 40), (13, 32),
                     (1, 64), (12, 72), (11, 56), (10, 48), (9, 88), (8, 80)):
        r.need(_store(reg, TEMP + off))
    # Compare all twelve words, including CCMP ...,#0,EQ for 128-bit fields.
    for a, b, reg, offset in ((1, None, 2, 64), (0, 17, 2, 0), (16, 15, 0, 16),
                              (14, 13, 16, 32), (12, None, 13, 72),
                              (11, 10, 13, 48), (9, 8, 11, 80)):
        if b is None:
            r.need(_load(reg, 0x70 + offset), _cmp(a, reg))
        else:
            other = {2: 1, 0: 17, 16: 15, 13: 12, 11: 10}[reg]
            r.need(_pair(reg, other, 31, 0x70 + offset, load=True),
                   _cmp(a, other), 0xfa400000 | reg << 16 | b << 5)
        r.branch(0x2b5c, NE)

    # Read end is n on success, zero for code 7, otherwise
    # min(n, width * (k / width + 1)).
    r.branch(0x2570, 0x3400001b)
    r.need(0x71001f7f)
    r.branch(0x2578, NE)
    r.need(0xd2800008)
    r.branch(0x258c)
    r.need(_mov(8, 20))
    r.branch(0x258c)
    r.branch(0x2ce0, 0xb4000015)
    r.need(0x9ad50ac8, 0x9b0856a8, _cmp(8, 20), 0x9a943108, _store(8, 0x218), _cmp(19, 8))
    r.branch(0x2bd0, NE)


def _reference(r):
    # Check the intervening ref_record call and preservation of k via X28.
    r.copy96(0, 0x220, base=23, limit=True)
    r.need(_cmp(25, 8))
    r.branch(0x26f4, HI)
    r.scratch(20, 0x2cd0)
    r.branch(0x2700, 0xb4000014)
    r.need(_mov(28, 22), 0xd2800016, _imm(23, 160), 0xcb160288,
           _cmp(8, 21), 0x9a953118, 0x8b160313)
    r.clear(0, 6)
    r.need(_load(8, 0x68), 0x9b1722c1, _add(26, 24, 1))
    r.clear(6, 8)
    r.need(0xf100075a)
    r.branch(0x26b4, EQ)
    r.need(_add(25, 1, 160), _add(0, 31, COLS))
    r.call(0x701c)
    r.need(_mov(1, 25))
    r.branch(0x2698)
    r.batch(0x2d7c, 0x270c, 24, 0x2b74)
    r.need(_mov(22, 19), _cmp(19, 20))
    r.branch(0x265c, LO)
    r.need(_imm(23, 0))
    r.branch(0x271c)
    r.need(0xd2800013, _imm(8, 7))
    r.branch(0x2734)
    r.need(_imm(23, 0), 0xd2800013)
    r.branch(0x2728)
    r.need(_cmp(0, 24))
    r.branch(0x2c54, HS)
    r.need(_mov(23, 1), 0x8b160013, _mov(22, 28), 0xd10006b9, _load(28, 0x60),
           _add(0, 31, COLS))
    r.call(0x180c)
    r.need(_mov(8, 23))
    r.copy96(0x220, COLS+16)
    r.need(_store(19, COLS), _store(8, COLS+8, 1))
    r.copy96(0x70, TEMP+16)
    r.need(_store(22, TEMP), 0x6b28037f, _store(27, TEMP+8, 1))
    r.branch(0x2b4c, NE)
    r.need(_cmp(19, 22))
    r.branch(0x2b4c, NE)
    for offset in (64, 0, 16, 32, 72, 48, 80):
        a, b = COLS+16+offset, TEMP+16+offset
        if offset in (64, 72):
            r.need(_load(8, a), _load(9, b), _cmp(8, 9))
        else:
            r.need(_load(8, a), _load(9, a+8), _load(10, b), _load(11, b+8),
                   _cmp(9, 11), 0xfa4a0100)
        r.branch(0x2b4c, NE)


def _retry(r):
    r.branch(0x2b04, 0x3400001b)  # CBZ W27 skips retry
    r.need(0x71001f7f)
    r.branch(0x2b04, EQ)  # code 7 also skips retry
    r.copy96(TOTALS, BEFORE, limit=True)
    r.need(_cmp(25, 8))
    r.branch(0x2908, HI)
    r.need(0xcb160297)  # SUB X23,X20,X22 = n - k
    r.scratch(23, 0x2cf0)
    r.need(_cmp(20, 22))
    r.branch(0x2914, NE)
    r.need(_imm(19, 0), 0xd2800018)
    r.branch(0x2a10)
    r.need(0xd2800018, _imm(19, 7))
    r.branch(0x2a18)

    # Save code. X26 starts at zero, X28 = min(n-k-X26, width).
    r.need(0xb9005bfb, 0xd280001a, _mov(27, 23), 0xcb1a02e8, _cmp(8, 21), 0x9a95311c)
    r.clear(0, 8)
    # X24 = hi. X19 saves k. X23 = k + lo. X1 = rows + 160 * X23.
    r.need(0x8b1a0398, _cmp(26, 24), 0x9a988348, _mov(19, 22), 0x8b1a02d7,
           _load(9, 0x68), _imm(10, 160), 0x9b0a26e1, 0xcb080356)
    r.branch(0x2998, 0xb4000016)
    r.need(_cmp(23, 20))
    r.branch(0x2c8c, HS)
    r.need(_add(23, 23, 1), _add(25, 1, 160), _add(22, 22, 1), _add(0, 31, COLS))
    r.call(0x701c)
    r.need(_mov(1, 25))
    r.branch(0x2970)
    r.batch(0x755c, 0x29f8, 28, 0x2bb8)
    r.need(_mov(26, 24), _mov(23, 27), _cmp(24, 27), _mov(22, 19))
    r.branch(0x291c, LO)
    r.need(_imm(19, 0))
    r.branch(0x2a08)
    # Out-of-line failure of the first producer's index assertion.
    r.need(_add(1, 31, 0x200), _add(0, 31, TEMP))
    r.address(2, 0x50180)
    r.call(0x3a214)
    r.branch(0x2d1c)
    # Refusal requires accepted < count. Accepted is relative to the suffix.
    r.need(_cmp(0, 28))
    r.branch(0x2ca4, HS)
    r.need(_mov(19, 1), 0x8b1a0018, _load(28, 0x60), 0xb9405bfb, _add(0, 31, COLS))
    r.call(0x180c)


def _result(r):
    r.need(_store(24, COLS))
    r.address(2, 0x504c8)
    r.need(_store(19, COLS+8, 1), _add(1, 31, TEMP), _add(0, 31, COLS),
           _store(31, TEMP), 0x6b33037f, _store(27, TEMP+8, 1))  # CMP W27,W19,UXTB
    r.branch(0x2bb0, NE)
    r.branch(0x2bb0, 0xb5000018)  # CBNZ X24
    for field in (0, 7, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11):
        r.need(_load(8, BEFORE + 8*field), _load(9, TOTALS + 8*field), _cmp(8, 9))
        r.branch(0x2ba0, NE)
    r.need(0xf87b5b88, _add(8, 8, 1), 0xf83b5b88, _add(0, 31, 0xd0))
    r.call(0x180c)
    r.need(_add(31, 31, 0x480))
    for i, (a, b) in reversed(list(enumerate(code.SAVES[1:], 1))):
        r.need(_pair(a, b, 31, 16*i, load=True))
    r.need(0xa8c66ffc, 0xd65f03c0)


def _assertions(r):
    for location, a, b, callee in ((None, COLS, TEMP, 0x39be8), (0x50420, TEMP, 0x70, 0x39c50),
                                   (0x50150, BEFORE, TEMP, 0x3a214)):
        if location:
            r.address(2, location)
        r.need(_add(0, 31, a), _add(1, 31, b))
        r.call(callee)
        r.branch(0x2d1c)
    r.need(_add(1, 31, TEMP), _add(0, 31, BEFORE))
    r.address(2, 0x50150)
    r.branch(0x29f0)
    r.need(_add(0, 31, BEFORE), _add(1, 31, TOTALS))
    r.call(0x39ba0)
    r.branch(0x2d1c)
    r.call(0x39c30)
    r.branch(0x2d1c)
    for location, a, b in ((0x50150, 0xd101a3a0, TEMP), (0x50450, _add(0, 31, 0x200), 0x218)):
        r.address(2, location)
        r.need(a, _add(1, 31, b))
        r.call(0x3a214)
        r.branch(0x2d1c)


def _panics(r):
    for i in range(3):
        if i == 2:
            r.address(2, 0x50198)
            r.need(_mov(0, 23), _mov(1, 20))
            r.call(0x3a1dc)
            r.branch(0x2d1c)
        r.address(0, 0x3f582)
        r.address(2, 0x50168)
        r.need(_imm(1, 36))
        r.call(0x3a304)
        r.branch(0x2d1c)
    for location in (0x503f0, 0x50468):
        r.need(_store(9, TEMP))
        r.address(4, location)
        r.branch(0x2cfc)
    r.address(0, 0x50438)
    r.call(0x3a45c)
    r.branch(0x2d1c)
    r.need(_store(9, TEMP))
    r.address(4, 0x50498)
    r.need(_add(2, 31, TEMP), _mem(8, 2, 8, load=False))
    r.address(0, 0x40dee)
    r.address(3, 0x502d0)
    r.need(_imm(1, 43))
    r.call(0x3a384)
    r.need(0xd4200020)


def check(image):
    """Check a linked arm.Image. Word indices are relative to check_case."""
    start, words = code._code(image, CORPUS + "10check_case")
    require(start == BASE + START and len(words) == 920, "unexpected check_case layout")
    for target, suffix in TARGETS.items():
        address, _ = code._code(image, suffix)
        require(address == BASE + target, "wrong check_case target " + suffix)
    calls = [i for i, word in enumerate(words)
             if word >> 26 == 0x25 and
             start + 4*(i + code.driver.arm.signed(word & 0x3ffffff, 26)) == BASE + 0x755c]
    require(calls == [318, 675], "unexpected check_case calls to record_batch")
    ranges, controls = {}, {}
    for lo, hi, reader in (
        (0x1f1c, 0x1f54, _entry), (0x22a0, 0x2484, _initial),
        (0x2484, 0x2598, _compare), (0x2598, 0x2830, _reference),
        (0x2830, 0x2a18, _retry), (0x2a18, 0x2b38, _result),
        (0x2b4c, 0x2be8, _assertions), (0x2c54, 0x2d20, _panics),
    ):
        def read(candidate):
            r = _Case(BASE + lo, candidate)
            reader(r)
            r.done()

        first, end = (lo - START) // 4, (hi - START) // 4
        key = reader.__name__.lstrip("_")
        ranges[key] = [first, end]
        controls[key] = code._changes(words[first:end], read)
    # Pin the otherwise uninterpreted oracle and landing pads as well.
    digest = sha256(image.read(start, 4*len(words))).hexdigest()
    require(digest == "e1290cd08cdcbf17f440bf0c9dc035ae8b8de38563250d31f9a8e77c9d3e48db",
            "different check_case bytes")
    return {"start": start, "sha256": digest, "word_count": len(words),
            "checked_half_open_words": ranges, "rejected_bits": controls,
            "adapter": BASE + 0x755c, "adapter_calls": calls,
            "retry": {"suffix_length": 593, "start_index": 656, "stride": 160,
                      "status_compare": 710, "accepted_zero": 713,
                      "unchanged_word_compares": list(range(716, 762, 4))}}
