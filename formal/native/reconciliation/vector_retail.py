"""Execute the retail fixture from the grouped thunk through its real callees.

This is a finite Unicorn replay under synthetic mappings and an LSE-capable
CPU. The two refusal cases enter the assertion handler, increment the shared
counter and stop before either outbound call runs. The only supplied runtime
binding is an artificial TLV resolver address. No host binary is executed.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

import unicorn as uc
from unicorn.arm64_const import UC_CPU_ARM64_MAX

if __package__:
    from . import closure_emulator as ce, vector_execution as batch, vector_caller as caller
else:
    import closure_emulator as ce
    import vector_execution as batch
    import vector_caller as caller

check, REG, MASK = batch.check, batch.REG, batch.MASK
SEED = 0x0123456789abcdef
EXPECTED = (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)
TLS = 0x410000000
SLIDE = 0x174000
BASE = caller.BASE+SLIDE
LOW, HIGH = TLS, BASE+0x445c0
COUNTER, RESOLVER = BASE+0x60cd0, BASE+0x60c00
SP = ce.SP-ce.PAGE+1456
LEDGER = SP-32-176


def fixture():
    # The distribution, seed and column order come from the pinned
    # selfcheck.rs and main.rs. Compute all prefixes with Python integers.
    state = SEED

    def draw():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        return (state*0x2545f4914f6cdd1d) & MASK

    totals = [0]*7
    columns = [bytearray(ce.ROWS*size) for size in ce.STRIDE]
    prefixes = [batch.serialize(totals)]
    for i in range(ce.ROWS):
        if draw() % 5 == 0:
            s = (100, 200, 300, 500, 1000)[draw() % 5]
            c = draw() % s if draw() % 10 == 0 else s
            k, n, f = 0, 0, 4
            totals[0] += 1
            totals[1] += s
            totals[2] += c
            totals[3] += s-c
        else:
            n = 1 + draw() % 3
            s = c = 0 if draw() % 3 == 0 else n*10
            k, f = 1, 11
            totals[4] += 1
            totals[5] += n
            totals[6] += c
        columns[0][i] = k
        columns[7][i] = f
        for j, v in enumerate((s, c, s-c, n, n, c if k else 0), 1):
            struct.pack_into("<Q", columns[j], i*8, v)
        if (i+1) % ce.WIDTH == 0 or i+1 == ce.ROWS:
            prefixes.append(batch.serialize(totals))
    check(tuple(totals) == EXPECTED and len(prefixes) == 17, "different retail fixture")
    return tuple(map(bytes, columns)), prefixes


def execute(data, columns, prefixes, counter, reject):
    cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
    cpu.ctl_set_cpu_model(UC_CPU_ARM64_MAX)
    cpu.mem_map(BASE, 0x84000, uc.UC_PROT_READ)
    cpu.mem_write(BASE, data)
    cpu.mem_protect(BASE, 0x50000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    cpu.mem_protect(BASE+0x60000, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    cpu.mem_write(COUNTER, ce.pack(counter))
    cpu.mem_write(RESOLVER, ce.pack(TLS))
    cpu.mem_map(TLS, ce.PAGE, uc.UC_PROT_EXEC)
    cpu.mem_map(ce.SP-ce.PAGE, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    cpu.mem_map(ce.RESULT+96-ce.PAGE, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    cpu.mem_write(ce.RESULT, ce.POISON)
    for p in (ce.CAPTURE, ce.HEADER):
        cpu.mem_map(p, ce.PAGE, uc.UC_PROT_READ)
    cpu.mem_write(ce.CAPTURE, ce.pack(ce.HEADER))
    for j, (p, end, col) in enumerate(zip(ce.BASES, ce.TOPS, columns, strict=True)):
        start = p-p%ce.PAGE
        cpu.mem_map(start, end-start, uc.UC_PROT_READ)
        cpu.mem_write(p, col)
        cpu.mem_write(ce.HEADER+24*j, ce.pack(ce.ROWS, p, ce.ROWS))
    if reject:
        # Refuse the first row. Both counter decisions must retain the
        # zero ledger, with no caller result publication.
        cpu.mem_write(ce.BASES[0], b"\xff")
    regs = dict(x0=ce.CAPTURE, x8=ce.RESULT, x30=ce.RETURN, sp=SP, x18=0x12345678)
    for key, value in regs.items():
        cpu.reg_write(REG[key], value)
    calls = []

    def observe(current, addr, size, _):
        n = len(calls)
        check(n < len(ce.RANGES) and current.reg_read(REG["x0"]) == LEDGER and
              current.mem_read(LEDGER, 96) == prefixes[n], "different incoming ledger")
        check(current.reg_read(REG["sp"]) == SP-368, "wrong batch frame")
        lo, hi = ce.RANGES[n]
        for j, (origin, size) in enumerate(zip(ce.BASES, ce.STRIDE, strict=True)):
            p = (current.reg_read(REG[f"x{j+1}"]) if j < 7 else
                 int.from_bytes(current.mem_read(SP-368, 8), "little"))
            check(current.mem_read(p, 16) == ce.pack(origin+lo*size, hi-lo), "different range")
        calls.append((lo, hi))

    entry = BASE+caller.BATCH
    cpu.hook_add(uc.UC_HOOK_CODE, observe, begin=entry, end=entry)
    stop = (HIGH if counter >> 63 else LOW) if reject else ce.RETURN
    cpu.emu_start(BASE+caller.THUNK, stop, timeout=180_000_000)
    check(cpu.reg_read(REG["pc"]) == stop and cpu.reg_read(REG["x18"]) == regs["x18"],
          "wrong return target or x18")
    final = (counter+int(reject)) & MASK
    check(cpu.mem_read(COUNTER, 8) == ce.pack(final), "wrong shared increment")
    if reject:
        check(cpu.mem_read(ce.RESULT, 96) == ce.POISON and len(calls) == 1 and
              cpu.mem_read(LEDGER, 96) == prefixes[0], "publication on refusal")
        check(cpu.reg_read(REG["sp"]) == SP-816 and cpu.reg_read(REG["x30"]) ==
              BASE+(0x21934 if counter >> 63 else 0x214ec), "wrong handler frame or link")
        check(cpu.mem_read(LEDGER+96, 9) == ce.pack(0)+b"\x06" and
              cpu.mem_read(LEDGER+112, 9) == ce.pack(ce.WIDTH)+b"\x00", "wrong refusal")
    else:
        check(calls == list(ce.RANGES) and cpu.reg_read(REG["sp"]) == SP, "incomplete retail chain")
        parts = struct.unpack("<12Q", prefixes[-1])
        result = ce.pack(*(parts[j] for j in (2, 1, 4, 3, 6, 5, 9, 8, 0, 7, 11, 10)))
        check(cpu.mem_read(ce.RESULT, 96) == result, "different retail tuple")
    return dict(calls=calls, stop=hex(stop), initial=counter, final=final)


def audit(image, kind="chain"):
    check(kind == "chain", "retail requires chain")
    data = caller.path_evidence.read_regular(image, 0x84000, "invalid chain")
    caller._canonical(data)
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"measure"
        path.write_bytes(data)
        caller._bind(caller.arm.Image(path), caller.arm.linked(path))
    columns, prefixes = fixture()
    runs = {name: execute(data, columns, prefixes, counter, reject)
            for name, counter, reject in (("return", 0, False), ("resolver", 0, True),
                                         ("diagnostic", MASK, True))}
    return dict(image_sha256=sha256(data).hexdigest(), kind=kind, slide=hex(SLIDE),
                unicorn=uc.__version__, seed=hex(SEED), totals=EXPECTED, runs=runs,
                columns=[sha256(v).hexdigest() for v in columns],
                prefixes=[v.hex() for v in prefixes])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    print(json.dumps(audit(parser.parse_args().image), indent=2))
