"""Prepare untrusted boundary candidates for the retail Sail checks.

Unicorn proposes the cuts. Every transition between them, including
the batches, has to execute independently in the generated Sail model.
"""
from dataclasses import dataclass
from hashlib import sha256
import struct
import json
import os
from pathlib import Path
import subprocess

import unicorn as uc
from unicorn.arm64_const import UC_CPU_ARM64_MAX

if __package__:
    from . import arm, isa_crosscheck as cross
else:
    import arm
    import isa_crosscheck as cross

# Fixed address layout for the independent Sail candidate observer.
ROWS, WIDTH, MASK = 1_000_000, 65_535, 2**64 - 1
RANGES = tuple((lo, min(ROWS, lo + WIDTH)) for lo in range(0, ROWS, WIDTH))
STRIDE = (1, 8, 8, 8, 8, 8, 8, 1)
PAGE = 4096
TOPS = tuple(0x202000000 + j * 0x1000000 for j in range(8))
BASES = tuple(p - s*ROWS for p, s in zip(TOPS, STRIDE, strict=True))
CAPTURE, HEADER, RESULT, RETURN = 0x320000000, 0x320002000, 0x330000fa0, 0x340000000
POISON = b"\xa5" * 96

# The thunk, the batch and the adapter that calls it in the grouped chain.
THUNK, BATCH, ADAPTER = 0x3628, 0x449d0, 0x1098c
BASE, STACK = (1 << 32)+0x174000, 0x310000000-PAGE
ENTRY, RESUME = BASE+BATCH, BASE+ADAPTER+72*4
check, regs = cross.check, cross.BANK
SP, LEDGER, TLS = STACK+1456, STACK+1248, 0x410000000


def pack(*words):
    return struct.pack(f"<{len(words)}Q", *words)


def batches(image, kind):
    from core_binding import checker_path
    sdk = Path(uc.__file__).resolve().parent
    env = os.environ.copy()
    for package in ("vector_trials", "image_fields", "timed_closure"):
        env[package.upper()] = str(checker_path("reconciliation/" + package))
    env["IMAGE_TOOL"] = str(checker_path("image"))
    command = Path(__file__).with_name("vector_execution.sh")
    result = subprocess.run(["sh", command, "--sdk", sdk, "--image", image, "--kind", kind],
                            capture_output=True, env=env)
    check(result.returncode == 0, result.stderr.decode().strip() or "different grouped code")
    return json.loads(result.stdout)


def replay(image, model="--unicorn", kind="chain"):
    """Reuse the checked package executables for the native emulator host."""
    from core_binding import checker_path
    sdk = Path(uc.__file__).resolve().parent
    env = os.environ.copy()
    for package in ("vector_checks", "retail_link"):
        env[package.upper()] = str(checker_path("reconciliation/" + package))
    if model in ("--unicorn", "--chain"):
        env["TIMED_CLOSURE"] = str(checker_path("reconciliation/timed_closure"))
        if model == "--chain":
            env["MACHO_IMAGE"] = str(checker_path("image"))
            command = Path(__file__).with_name("closure_emulator.sh")
            return json.loads(subprocess.check_output(
                ["sh", command, "--unicorn-sdk", sdk, "--image", image, "--kind", kind, "--mutations"], env=env))
        env["IMAGE_TOOL"] = str(checker_path("image"))
    env["VECTOR_TRIALS"] = str(checker_path("reconciliation/vector_trials"))
    command = Path(__file__).with_name("retail_link") / "run.sh"
    return json.loads(subprocess.check_output(["sh", command, model, sdk, image], env=env))


def bank(r):
    check(r.keys() == regs.keys(), "missing caller register")
    return (pack(r["pc"], *(r[f"x{i}"] for i in range(31)), r["sp"], r["nzcv"]) +
            b"".join(r[f"q{i}"].to_bytes(16, "little") for i in range(32)))


MASKS = (None, bytes(i | 1 for i in range(256)), bytes(i | 2 for i in range(256)))


class Observer:
    """Collect an independent frame and byte masks from Unicorn memory hooks."""

    def __init__(self):
        self.records = []

    def begin(self, i, spans):
        check(i == len(self.records), "wrong segment order")
        self.bounds = [(p, p+len(b)) for p, b in spans]
        self.counts = [[0, 0] for _ in spans]
        self.maps = [bytearray(len(b)) for _, b in spans]
        self.index = i
        self.fault = None

    def access(self, cpu, kind, address, size, value, user):
        # The eight independent columns end at successive 16 MiB boundaries.
        if address < STACK:
            j = 5 + (address - (TOPS[0] - (1 << 24))) // (1 << 24)
        elif address < CAPTURE:
            j = 0
        elif address < HEADER:
            j = 2
        elif address < RESULT-PAGE:
            j = 3
        else:
            j = 1
        write = kind == uc.UC_MEM_WRITE
        if not (0 <= j < len(self.maps) and self.bounds[j][0] <= address and
                address+size <= self.bounds[j][1] and size > 0 and
                (not write or j == 0 or (j == 1 and self.index == 32))):
            self.fault = (kind, address, size)
            cpu.emu_stop()
            return
        self.counts[j][write] += size
        lo = address-self.bounds[j][0]
        region = self.maps[j]
        if j >= 5:
            region[lo:lo+size] = b"\x01"*size
        else:
            region[lo:lo+size] = region[lo:lo+size].translate(MASKS[1+write])

    def end(self):
        check(self.fault is None, f"out-of-frame Unicorn access {self.fault}")
        self.records.append((self.counts, [bytes(b) for b in self.maps]))


@dataclass(frozen=True)
class State:
    registers: dict
    stack: bytes
    result: bytes

    def identity(self):
        check(self.registers.keys() == regs.keys() and len(self.stack) == PAGE
              and len(self.result) == 96, "incomplete retail state")
        raw = b"".join(self.registers[k].to_bytes(16, "little") for k in sorted(regs))
        return dict(registers_sha256=sha256(raw).hexdigest(), stack_sha256=sha256(self.stack).hexdigest(),
                    result_sha256=sha256(self.result).hexdigest(), pc=hex(self.registers["pc"]))


def fixtures(data):
    arm.run_checker("reconciliation/vector_checks", ["canonical"], [data])
    wire = arm.run_checker("reconciliation/vector_trials", ["retail"], [])
    check(len(wire) == 50_001_632 and sha256(wire).hexdigest() ==
          "868250aedd3a87373d120e31be464a1060defc8c4b06b697f7dc3c881212483d",
          "different retail fixture")
    columns = []
    pos = 0
    for size in STRIDE:
        end = pos+size*ROWS
        columns.append(wire[pos:end])
        pos = end
    columns = tuple(columns)
    prefixes = [wire[i:i+96] for i in range(pos, len(wire), 96)]
    desc = b"".join(pack(ROWS, p, ROWS) for p in BASES)
    live = [(CAPTURE, pack(HEADER)), (HEADER, desc), (BASE, data)]
    return live, columns, prefixes


def opening():
    r = dict.fromkeys(regs, 0)
    r.update(x0=CAPTURE, x8=RESULT, x30=RETURN, sp=SP,
             x18=0x12345678, pc=BASE+THUNK)
    return State(r, b"\x5a"*PAGE, POISON)


def publication(prefix):
    parts = struct.unpack("<12Q", prefix)
    return pack(*(parts[j] for j in (2, 1, 4, 3, 6, 5, 9, 8, 0, 7, 11, 10)))


def candidates(live, columns, prefixes, observer=None):
    """Sample the actual call and return sites during one Unicorn execution."""
    cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
    cpu.ctl_set_cpu_model(UC_CPU_ARM64_MAX)
    cpu.mem_map(BASE, 0x84000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    cpu.mem_map(STACK, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    cpu.mem_map(RESULT+96-PAGE, PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    for addr in (HEADER, CAPTURE):
        cpu.mem_map(addr, PAGE, uc.UC_PROT_READ)
    for origin, end, col in zip(BASES, TOPS, columns, strict=True):
        start = origin-origin%PAGE
        cpu.mem_map(start, end-start, uc.UC_PROT_READ)
        cpu.mem_write(origin, col)
    initial = opening()
    for addr, value in live+[(STACK, initial.stack), (RESULT, initial.result)]:
        cpu.mem_write(addr, value)
    cpu.reg_write_batch([(regs[k], v) for k, v in initial.registers.items()])
    states = [initial]
    if observer is not None:
        cpu.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, observer.access)
        observer.begin(0, install(0, initial, live, columns))

    def checkpoint(current, address, size, user):
        i = len(states)-1
        target = RETURN if i == 32 else RESUME if i % 2 else ENTRY
        check(i <= 32 and address == target and size == 4, "unexpected caller boundary")
        if observer is not None:
            observer.end()
        values = current.reg_read_batch(list(regs.values()))
        state = State(dict(zip(regs, values, strict=True)), bytes(current.mem_read(STACK, PAGE)),
                      bytes(current.mem_read(RESULT, 96)))
        check(state.registers["pc"] == target, "missed caller boundary")
        post(i, states[-1], state, prefixes)
        states.append(state)
        if observer is not None and i < 32:
            observer.begin(i+1, install(i+1, state, live, columns))

    for pc in (ENTRY, RESUME):
        cpu.hook_add(uc.UC_HOOK_CODE, checkpoint, begin=pc, end=pc)
    cpu.emu_start(initial.registers["pc"], RETURN, count=20_069_980)
    check(len(states) == 33 and cpu.reg_read(regs["pc"]) == RETURN, "incomplete retail execution")
    checkpoint(cpu, RETURN, 4, None)
    for p, original in [*live, *zip(BASES, columns, strict=True)]:
        check(cpu.mem_read(p, len(original)) == original, "changed read-only input")
    return states


def post(i, before, after, prefixes):
    r = after.registers
    check(r["x18"] == 0x12345678, "platform register changed")
    if i == 32:
        check((r["pc"], r["sp"]) == (RETURN, SP) and
              after.result == publication(prefixes[16]), "wrong final publication")
        return
    check(after.result == POISON, "early publication")
    lo, hi = RANGES[i//2]
    if i % 2:
        check((r["pc"], r["sp"], r["x0"], r["x1"]) ==
              (RESUME, SP-368, hi-lo, 0), "wrong batch return")
        expected = bytearray(before.stack)
        expected[LEDGER-STACK:LEDGER-STACK+96] = prefixes[i//2+1]
        check(after.stack[1088:] == expected[1088:], "wrong ledger or changed caller frame")
    else:
        check(r["pc"] == ENTRY, "wrong batch entry")
        payload = bank(r) + after.stack + pack(lo, hi) + prefixes[i//2]
        arm.run_checker("reconciliation/retail_link", ["incoming"], [payload])


def install(i, state, live, columns):
    # The stack is writable throughout. Only the final caller segment
    # may write the output.
    memory = [(STACK, state.stack), (RESULT, state.result), *live]
    if i % 2:
        lo, hi = RANGES[i//2]
        memory.extend((base+lo*stride, col[lo*stride:hi*stride])
                      for base, stride, col in zip(BASES, STRIDE, columns, strict=True))
    return memory
