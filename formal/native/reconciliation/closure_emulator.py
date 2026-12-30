#!/usr/bin/env python3
"""Replay the linked Darwin ARM64 timing closure, adapter and batch together.

    python3.12 -m pip install unicorn==2.1.4
    python3.12 -OB formal/native/reconciliation/closure_emulator.py \
        --evidence target/services-02 --mutations

Each case uses one emu_start with synthetic columns. Only the three pinned
instruction regions are loaded. No host call repairs registers or publishes
totals between batches. Stop on return or at the entry to assert_failed,
before executing any assertion code. This finite cross-check assumes the
measured Rust ABI. It is neither a proof nor a performance measurement.
"""
import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import struct

import unicorn as uc
from unicorn import arm64_const as regs

if __package__:
    from . import arm
else:
    import arm

require = arm.require
PINS = {
    "leading": ("1af12549c15987e8699567d90da69272d536b8147b5d218d3bf3c595a27182de",
                arm.CALLER_BODIES["LEADING"], 544),
    "collected": ("b4199e4afda2724dc80dbb2f1f7f5562a9a0cc3a167855d5a600a8e22bce6052",
                  arm.CALLER_BODIES["COLLECTED"], 544),
}
CLOSURE = "5dfa17216e9bafd1263743d121675b1995fbacb8e36c058eb35703136955fa73"
ADAPTER = "c077971cd52228f443ff1305a20ee05e044cbf8ad66f1279e7e21e0385f3c693"
ROWS, WIDTH, MASK = 1_000_000, 65_535, 2**64 - 1
RANGES = tuple((lo, min(ROWS, lo + WIDTH)) for lo in range(0, ROWS, WIDTH))
STRIDE = (1, 8, 8, 8, 8, 8, 8, 1)
PAGE = 4096
# High, non-overlapping addresses exercise 64-bit pointer arithmetic. Each
# column and the result buffer end immediately before an unmapped page.
TOPS = tuple(0x202000000 + j * 0x1000000 for j in range(8))
BASES = tuple(p - s*ROWS for p, s in zip(TOPS, STRIDE, strict=True))
SP, CAPTURE, HEADER, RESULT, RETURN = 0x310000000, 0x320000000, 0x320002000, 0x330000fa0, 0x340000000
LEDGER = SP - 176
BATCH_SP = LEDGER - 160
X = [getattr(regs, f"UC_ARM64_REG_X{i}") for i in range(31)]
Q = [getattr(regs, f"UC_ARM64_REG_Q{i}") for i in range(32)]
POISON = b"\xa5" * 96


def extract(root, name):
    path = root / ("niuepay-" + name) / "chain" / "measure"
    image = arm.extract_caller(path, PINS[name])
    kernel = arm.linked(path)
    require(sha256(kernel).hexdigest() == PINS[name][1], "batch changed during extraction")
    require(sha256(image.closure).hexdigest() == CLOSURE and sha256(image.bridge).hexdigest() == ADAPTER,
            "unexpected Rust closure or adapter")
    arm.run_checker(arm.TIMED, ["caller-bind"], [arm.encoded([image.packet()])])
    arm.adapter_project(image.adapter, image.batch, image.bridge)
    return image, kernel


def pack(*words):
    return struct.pack(f"<{len(words)}Q", *words)


@dataclass(frozen=True)
class Expected:
    lo: int
    hi: int
    accepted: int
    code: int
    ledger: bytes
    result: bytes


def fixtures(cpu, refuse):
    """Periodic rows with a closed-form, arbitrary-precision prefix oracle.

    Pure payment and maintenance blocks alternate with two transition-heavy
    blocks. Vary the fees and counts across boundaries. The chosen amounts
    force carries in every 128-bit accumulator. A malformed row must
    cause refusal before crediting that row or any row after it.
    """
    require(refuse is None or 0 <= refuse < ROWS, "failure index outside input")
    expected = []
    m = scheduled = collected = waived = p = count = paid = 0
    for j, (lo, hi) in enumerate(RANGES):
        fee, qualifying = MASK - 19*j, MASK - 101 - j
        credit, discount = 2**63 + 37*j, 2**62 - 13*j
        payment = (1, fee, fee, 0, qualifying, qualifying, fee, 11)
        maintenance = (0, credit + discount, credit, discount, 0, 0, 0, 4)
        pattern = ((payment,), (maintenance,), (payment, maintenance), (maintenance, payment))[j % 4]
        size = hi - lo
        for c, stride in enumerate(STRIDE):
            values = [r[c] for r in pattern]
            period = bytes(values) if stride == 1 else pack(*values)
            raw = (period * ((size + len(pattern) - 1) // len(pattern)))[:size*stride]
            cpu.mem_write(BASES[c] + lo*stride, raw)
        if refuse is not None and refuse < lo:
            continue
        bad = refuse is not None and lo <= refuse < hi
        used = refuse - lo if bad else size
        code = 0
        if bad:
            if refuse == WIDTH:
                # First maintenance receipt after a completed payment block.
                cpu.mem_write(BASES[7] + refuse, b"\x00")
                code = 2
            elif refuse == ROWS - 1:
                cpu.mem_write(BASES[0] + refuse, b"\x02")
                code = 6
            else:
                cpu.mem_write(BASES[1] + 8*refuse, pack(pattern[used % len(pattern)][1] ^ 1))
                code = 1
        payments = (used, 0, (used+1)//2, used//2)[j % 4]
        fees = used - payments
        m += fees
        scheduled += fees * (credit + discount)
        collected += fees * credit
        waived += fees * discount
        p += payments
        count += payments * qualifying
        paid += payments * fee

        def wide(v):
            return divmod(v, 1 << 64)

        ledger = pack(m, *wide(scheduled), *wide(collected), *wide(waived),
                      p, *wide(count), *wide(paid))
        # The returned Rust tuple has a distinct layout and low limbs first.
        result = pack(*wide(scheduled)[::-1], *wide(collected)[::-1], *wide(waived)[::-1],
                      *wide(count)[::-1], m, p, *wide(paid)[::-1])
        expected.append(Expected(lo, hi, used, code, ledger, result))
    return expected


def addresses(start, order, size):
    return [start + offset + j for offset in order for j in range(size)]


class Replay:
    def __init__(self, image, kernel, refuse):
        self.image = image
        cpu = self.cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
        regions = ((image.first, image.closure), (image.adapter, image.bridge),
                   (image.batch, kernel))
        pages = {image.panic // PAGE}
        for start, body in regions:
            pages.update(range(start // PAGE, (start + len(body) - 1) // PAGE + 1))
        for page in sorted(pages):
            cpu.mem_map(page * PAGE, PAGE, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
        for start, body in regions:
            cpu.mem_write(start, body)
        cpu.mem_map(SP - PAGE, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.mem_map(RESULT + 96 - PAGE, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        cpu.mem_write(LEDGER, POISON)
        cpu.mem_write(RESULT, POISON)
        for addr in (CAPTURE, HEADER):
            cpu.mem_map(addr, PAGE, uc.UC_PROT_READ)
        cpu.mem_write(CAPTURE, pack(HEADER))
        for c, (base, top) in enumerate(zip(BASES, TOPS, strict=True)):
            page = base - base % PAGE
            cpu.mem_map(page, top - page, uc.UC_PROT_READ)
            cpu.mem_write(HEADER + 24*c, pack(ROWS, base, ROWS))
        self.expected = fixtures(cpu, refuse)

        rng = Random(0x1925721)
        for reg in X + Q:
            cpu.reg_write(reg, rng.getrandbits(128 if reg in Q else 64))
        for reg, value in ((X[0], CAPTURE), (X[8], RESULT), (X[30], RETURN),
                           (regs.UC_ARM64_REG_SP, SP)):
            cpu.reg_write(reg, value)
        self.incoming = self.saved()
        self.phase = "closure"
        self.calls = 0
        self.observed = []
        self.closure_path = []
        self.adapter_path = []
        self.ledger_writes = []
        self.output_writes = []
        self.depth = self.frames = 0
        self.hooks = []
        for first, last, fn in ((image.first, image.first + len(image.closure) - 4, self.closure),
                                (image.adapter, image.adapter + len(image.bridge) - 4, self.adapter),
                                (image.batch, image.batch, self.batch),
                                (image.batch + 35*4, image.batch + 35*4, self.frame),
                                (image.panic, image.panic, self.assertion)):
            self.hooks.append(cpu.hook_add(uc.UC_HOOK_CODE, fn, begin=first, end=last))
        self.hooks.append(cpu.hook_add(uc.UC_HOOK_MEM_WRITE, self.write))

    def saved(self):
        read = self.cpu.reg_read
        return tuple(read(reg) for reg in X[18:]) + tuple(read(reg) & MASK for reg in Q[8:16])

    def sp(self):
        return self.cpu.reg_read(regs.UC_ARM64_REG_SP)

    def write(self, cpu, access, addr, size, value, _):
        end = addr + size
        if self.phase == "closure" and RESULT <= addr and end <= RESULT + 96:
            self.output_writes.extend(range(addr, end))
            return
        if self.phase in ("closure", "batch") and LEDGER <= addr and end <= LEDGER + 96:
            self.ledger_writes.extend(range(addr, end))
            return
        lower, upper = {"closure": (LEDGER + 96, SP), "adapter": (BATCH_SP, LEDGER),
                        "batch": (BATCH_SP - 544, BATCH_SP)}[self.phase]
        require(lower <= addr and end <= upper, f"unexpected {self.phase} store at {addr:#x}")

    def closure(self, cpu, addr, size, _):
        pc = (addr - self.image.first) // 4
        self.closure_path.append(pc)
        if self.phase == "adapter":
            require(self.adapter_path == [0, 1, *range(5, 77)], "wrong adapter control flow")
            require(pc == arm.CALLER_SITES[self.calls] + 1 and self.sp() == LEDGER,
                    "wrong adapter return site or stack")
            require(self.saved() == self.adapter_saved, "adapter clobbered saved registers")
            self.check_pair("adapter")
            self.calls += 1
            self.phase = "closure"
        require(self.phase == "closure", "closure entered before adapter return")

    def adapter(self, cpu, addr, size, _):
        pc = (addr - self.image.adapter) // 4
        read = cpu.reg_read
        if pc == 0:
            require(self.phase == "closure" and self.calls < len(self.expected),
                    "unexpected adapter call")
            expected = self.expected[self.calls]
            require(self.sp() == LEDGER and read(X[30]) == self.image.first + 4*(arm.CALLER_SITES[self.calls]+1),
                    "wrong closure link")
            require([read(reg) for reg in X[:4]] == [LEDGER, HEADER, expected.lo, expected.hi],
                    "wrong closure range or pointers")
            if self.calls == 0:
                require(self.ledger_writes == addresses(LEDGER, (64, 32, 0), 32),
                        "wrong initial ledger stores")
            else:
                require(not self.ledger_writes, "unplanned writes between calls")
            prior = self.expected[self.calls-1].ledger if self.calls else bytes(96)
            require(cpu.mem_read(LEDGER, 96) == prior, "wrong opening ledger")
            self.adapter_saved = self.saved()
            self.adapter_path = []
            self.ledger_writes.clear()
            self.phase = "adapter"
        elif pc == 72:
            require(self.phase == "batch" and self.sp() == BATCH_SP, "wrong batch return")
            require(self.saved() == self.batch_saved, "batch clobbered saved registers")
            self.check_pair("batch")
            require(self.ledger_writes == list(range(LEDGER, LEDGER + 96)), "wrong ledger write trace")
            require(cpu.mem_read(LEDGER, 96) == self.expected[self.calls].ledger, "wrong ledger bytes")
            self.ledger_writes.clear()
            self.phase = "adapter"
        require(self.phase == "adapter", "wrong adapter entry")
        self.adapter_path.append(pc)

    def check_pair(self, source):
        row = self.expected[self.calls]
        actual = self.cpu.reg_read(X[0]), self.cpu.reg_read(X[1]) & 255
        require(actual == (row.accepted, row.code), f"wrong {source} outcome")
        if source == "adapter":
            self.observed.append(actual)

    def batch(self, cpu, addr, size, _):
        require(self.phase == "adapter" and self.adapter_path[-1] == 71 and self.sp() == BATCH_SP,
                "wrong batch entry")
        require(cpu.reg_read(X[0]) == LEDGER and cpu.reg_read(X[30]) == self.image.adapter + 72*4,
                "wrong adapter link or ledger")
        row = self.expected[self.calls]
        pointers = [cpu.reg_read(r) for r in X[1:8]]
        pointers.append(int.from_bytes(cpu.mem_read(BATCH_SP, 8), "little"))
        for c, ptr in enumerate(pointers):
            require(ptr == BATCH_SP + 16*(c+1), "wrong descriptor pointer")
            require(cpu.mem_read(ptr, 16) == pack(BASES[c] + row.lo*STRIDE[c], row.hi - row.lo),
                    "wrong descriptor contents")
        self.batch_saved = self.saved()
        self.phase = "batch"

    def frame(self, cpu, addr, size, _):
        # The first memory write can be above the bottom of the frame.
        # Observe the SP directly after word 34 allocates the local area.
        self.depth = SP - self.sp()
        require(self.phase == "batch" and self.depth == 176 + 160 + 544, "wrong private stack extent")
        self.frames += 1

    def assertion(self, cpu, addr, size, _):
        cpu.emu_stop()
        require(self.phase == "closure" and self.sp() == LEDGER and self.calls == len(self.expected),
                "unexpected assertion")
        row = self.expected[-1]
        require(row.code != 0 and cpu.reg_read(X[30]) == self.image.first + 281*4, "wrong panic link")
        for reg, offset, count, code in ((X[0], 96, row.accepted, row.code),
                                         (X[1], 112, row.hi-row.lo, 0)):
            ptr = LEDGER + offset
            require(cpu.reg_read(reg) == ptr and cpu.mem_read(ptr, 9) == pack(count) + bytes([code]),
                    "wrong assertion arguments")

    def run(self):
        cpu = self.cpu
        # A wall timeout catches accidental loops without a per-instruction hook.
        cpu.emu_start(self.image.first, RETURN, timeout=30_000_000)
        row = self.expected[-1]
        stop = self.image.panic if row.code else RETURN
        require(cpu.reg_read(regs.UC_ARM64_REG_PC) == stop, "wrong stop or emulator timeout")
        require(self.phase == "closure" and self.calls == len(self.expected), "wrong completed calls")
        require(self.frames == self.calls, "missing batch frame")
        require(not self.ledger_writes, "unexpected late ledger stores")
        if row.code:
            # The first comparison checks count, the second checks status.
            site = arm.CALLER_SITES[self.calls-1]
            branch = site + (6 if self.calls <= 2 else 7)
            expected_path = [*range(branch+1), 278, 279, 280]
            require(not self.output_writes and cpu.mem_read(RESULT, 96) == POISON,
                    "published tuple after refusal")
        else:
            expected_path = list(range(278))
            require(self.sp() == SP and self.saved() == self.incoming, "closure did not restore ABI")
            require(self.output_writes == addresses(RESULT, (0, 16, 32, 64, 48, 80), 16),
                    "wrong tuple write trace")
            require(cpu.mem_read(RESULT, 96) == row.result, "wrong tuple bytes")
        require(self.closure_path == expected_path, "wrong closure control flow")
        accepted = sum(local for local, _ in self.observed)
        code = self.observed[-1][1]
        require(accepted == row.lo + row.accepted, "wrong accumulated count")
        return {"calls": self.calls, "accepted": accepted, "code": code,
                "exit": "assert_failed" if code else "return", "stack": self.depth,
                "ledger": sha256(cpu.mem_read(LEDGER, 96)).hexdigest(),
                "result": None if code else sha256(cpu.mem_read(RESULT, 96)).hexdigest()}


def replay(image, kernel, refuse):
    run = Replay(image, kernel, refuse)
    try:
        return run.run()
    finally:
        for hook in run.hooks:
            run.cpu.hook_del(hook)


def controls(image, kernel):
    """Change a single instruction after pinning. Require the intended diagnostic."""
    edits = (
        # Change the first hi by one.
        ("closure", 18, 0x529fffe3, 0x529fffc3, 0, "wrong closure range or pointers"),
        # Skip the count mismatch branch. The status branch still reaches panic.
        ("closure", 25, 0x54001fa1, 0xd503201f, 0, "wrong closure control flow"),
        # Pass the ledger pointer in place of the eighth descriptor.
        ("bridge", 63, 0xf90003e8, 0xf90003e0, 0, "wrong descriptor pointer"),
        # Drop a store of zero over zero. The final bytes alone cannot detect it.
        ("kernel", 975, 0xf9002c0c, 0xd503201f, 0, "wrong ledger write trace"),
        # Store zero instead of the paid low limb on a productive call.
        ("kernel", 975, 0xf9002c0c, 0xf9002c1f, WIDTH, "wrong ledger bytes"),
        # Keep the successful ledger but corrupt the returned scheduled total.
        ("closure", 267, 0xa900266a, 0xa900267f, None, "wrong tuple bytes"),
    )
    rejected = []
    for region, index, original, new, refuse, reason in edits:
        raw = bytearray(kernel if region == "kernel" else getattr(image, region))
        require(struct.unpack_from("<I", raw, index*4)[0] == original, "wrong mutation site")
        struct.pack_into("<I", raw, index*4, new)
        modified = image if region == "kernel" else replace(image, **{region: bytes(raw)})
        try:
            replay(modified, bytes(raw) if region == "kernel" else kernel, refuse)
        except ValueError as error:
            require(str(error) == reason, f"unexpected rejection of {region}[{index}]: {error}")
            rejected.append(reason)
            continue
        raise ValueError(f"accepted changed {region}[{index}]")
    return rejected


def audit(root, mutations=False, builds=None):
    reports = {}
    cases = {"success": None, "first": 0, "after_full": WIDTH, "last": ROWS-1}
    for name in builds or PINS:
        image, kernel = extract(root, name)
        results = {case: replay(image, kernel, stop) for case, stop in cases.items()}
        if reports:
            require(results == next(iter(reports.values()))["cases"], "different closure outcomes")
        reports[name] = {"image": PINS[name][0], "batch": PINS[name][1], "cases": results}
        if mutations:
            reports[name]["rejected"] = controls(image, kernel)
    return {"unicorn": uc.__version__, "closure": CLOSURE, "adapter": ADAPTER,
            "rows": ROWS, "chunk": WIDTH, "builds": reports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--build", choices=PINS, action="append", help="default: both measured images")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(audit(args.evidence, args.mutations, args.build), indent=2, sort_keys=True))
