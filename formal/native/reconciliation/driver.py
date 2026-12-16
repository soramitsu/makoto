"""Recover the 16 actual checked calls in the optimized Rust timing closure.

The Rust layout of the captured columns pointer and of the returned tuple
is specific to this build. Follow the success path up to RET. Each failed
assertion must branch to the shared call of core::panicking::assert_failed.
"""
import hashlib
from pathlib import Path
import struct

if __package__:
    from . import arm
else:
    import arm

require = arm.require
HERE = Path(__file__).resolve().parent
RESULT = "sl sh cl ch wl wh ql qh m p pl ph".split()


def unique(image, suffix):
    names = [s for s in image._symbols if s.endswith(suffix)]
    require(len(names) == 1, f"ambiguous or absent timing symbol {suffix}")
    address, raw = image.symbol(names[0])
    require(address % 4 == 0 and image.function(address) == (names[0], raw),
            "ambiguous timing entry")
    return address, raw


def read(words, base, wrapper, panic):
    """Check the frame, arguments, calls, assertions and returned tuple."""
    require(len(words) == 281, "unexpected timing closure extent")
    i = 0
    failure = 278

    def take():
        nonlocal i
        require(i < len(words), "truncated timing closure")
        i += 1
        return words[i-1]

    def need(*expected):
        for value in expected:
            require(take() == value, f"unexpected timing instruction at {i-1}")

    def call(address):
        word = take()
        require(word & 0xfc000000 == 0x94000000 and
                base + 4 * (i-1 + arm.signed(word & 0x3ffffff, 26)) == address,
                f"wrong BL target at {i-1}")

    def literal(reg):
        pos = i
        word = take()
        op = word & 0xffe0001f
        if op in (0x52800000 | reg, 0xd2800000 | reg):  # unshifted MOVZ
            value = (word >> 5) & 65535
        elif word & 0xffe0ffff == 0x32003fe0 | reg and (word >> 16) & 31 in (29, 30, 31):
            # ORR Wd,WZR,#imm with a run of 16 ones rotated right.
            value = 65535 << (32 - ((word >> 16) & 31))
        else:
            raise ValueError(f"expected range constant for x{reg} at {pos}")
        if words[i] & 0xffe0001f == 0x72a00000 | reg:  # MOVK Wd,#imm,LSL #16
            value = (value & 65535) | (((take() >> 5) & 65535) << 16)
        return value

    def mismatch():
        # Every error path goes to the same assertion and cannot silently continue.
        need(0x54000001 | ((failure-i) << 5))

    # 176-byte private stack. Save x19..22, FP, LR, retain the result
    # pointer (x8) in x19, then zero [sp,sp+96) with six Q-register stores.
    need(0xd102c3ff, 0xa90857f6, 0xa9094ff4, 0xa90a7bfd, 0x910283fd, 0xaa0803f3)
    need(0x6f00e400, 0xad0203e0, 0xad0103e0, 0xad0003e0)
    # Load the captured &Columns via x0, stage it through the black_box
    # slot at fp-48, and hold it in callee-saved x20 across all calls.
    need(0xf9400008, 0xf81d03a8, 0xd100c3a8, 0xf85d03b4)
    calls = []
    for index in range(16):
        expected = literal(21) if index < 2 else None
        need(0x910003e0, 0xaa1403e1)  # x0 = sp, x1 = x20
        lo, hi = literal(2), literal(3)
        site = i
        call(wrapper)
        # Actual and expected pairs occupy stack slots 96 and 112.
        need(0xf81c03a0, 0x381c83a1)
        if expected is None:
            expected = literal(8)
            counter = 8
        else:
            counter = 21
        need(0xf81d03a0 | counter, 0x381d83bf, 0xeb00001f | (counter << 16))
        mismatch()
        need(0x72001c3f)  # TST w1,#0xff
        mismatch()
        require(lo < hi and expected == hi-lo <= 65535, f"wrong expected length at call {index}")
        calls.append((site, lo, hi))

    # Map the little-endian limb pairs to the Rust return buffer. Track
    # registers rather than relying on an ordering of the six stores.
    regs = {}
    fields = [None] * 12
    for load in (True, False):
        for _ in range(6):
            pair = take()
            reg, other, slot = pair & 31, (pair >> 10) & 31, (pair >> 15) & 127
            op = 0xa94003e0 if load else 0xa9000260
            require(pair & 0xffc003e0 == op and reg != other and slot < 11,
                    "invalid tuple transfer")
            for j, r in enumerate((reg, other)):
                if load:
                    require(r not in regs and r < 18, "invalid tuple register")
                    regs[r] = arm.FIELDS[slot+j]
                else:
                    require(r in regs and fields[slot+j] is None, "duplicate or unknown result")
                    fields[slot+j] = regs[r]
    require(fields == RESULT, "wrong tuple layout")
    need(0xa94a7bfd, 0xa9494ff4, 0xa94857f6, 0x9102c3ff, 0xd65f03c0)
    require(i == failure, "wrong assertion block offset")
    need(0xd10103a0, 0xd100c3a1)
    call(panic)
    require(i == len(words), "trailing instructions")
    return calls


def lift(path, controls=False):
    image = arm.Image(path)
    base, body = unique(image, "_4main6corpus3runs_0B5_")
    wrapper, _ = unique(image, "_4main6corpus3ffi12record_batch")
    handlers = [s for s in image._symbols if "4core9panicking13assert_failedTyhE" in s]
    require(len(handlers) == 1, "ambiguous assertion handler")
    panic = image.address(handlers[0])
    words = list(struct.unpack("<281I", body))
    calls = read(words, base, wrapper, panic)
    depth = 176 + 160 + arm.frame_bytes(path)
    intervals = ", ".join(f"({lo}, {hi})" for _, lo, hi in calls)
    template = (HERE / "Timed.lean.in").read_text(encoding="utf-8")
    report = {"instructions": len(words), "timed_entry": hex(base), "wrapper": hex(wrapper),
              "calls": calls, "stack_bytes": 176, "return_order": RESULT,
              "sha256": hashlib.sha256(body).hexdigest(),
              "requires": [
                  "x0 points to the captured Columns reference and x8 to the 96-byte result",
                  "Observed Rust tuple layout, disjoint writable result and aligned private stack",
                  f"{depth} writable stack bytes including adapter and batch, nonreturning assertion",
              ]}
    code = template.replace("@RANGES@", intervals)
    if controls:
        count, gap = changed(words, base, wrapper, panic)
        report.update(rejected_changes=count, gap_controls=1)
        ranges = ", ".join(f"({lo}, {hi})" for _, lo, hi in gap)
        code += (f"\nopen NiuePay.Batch in\nexample : covers [{ranges}] 0 1000000 = false := "
                 "by simp [covers]\n")
    return code, report


def changed(words, base, wrapper, panic):
    # Include a gap with a still-consistent expected count. A local call
    # check alone cannot catch it. The Lean coverage equation must reject it.
    tests = [(0, 0x400), (9, 1), (13, 1), (15, 0x400), (16, 0x10000),
             (19, 1), (24, 0x10000), (25, 0x20), (26, 0x400), (27, 1),
             (48, 0x1000), (248, 0x20), (254, 0x20), (267, 1), (275, 0x400),
             (277, 0x20), (280, 1)]
    for pc, bit in tests:
        mutant = words.copy()
        mutant[pc] ^= bit
        try:
            read(mutant, base, wrapper, panic)
        except ValueError:
            continue
        raise ValueError(f"accepted changed timing instruction at {pc}")
    gap = words.copy()
    gap[14] ^= 32  # expected = 65534
    gap[18] ^= 32  # first hi = 65534, second lo still 65535
    return len(tests), read(gap, base, wrapper, panic)
