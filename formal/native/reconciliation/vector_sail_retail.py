"""Compare Sail and Unicorn at each caller boundary on the seeded retail input.

The linked batch and its scalar fallback execute in Unicorn. After each
return, copy its entire private stack and visible register file into Sail
to resume both callers. The result is a mixed execution with 17 compared
stops, not a full million-row execution on Sail.
"""
from hashlib import sha256
import struct

if __package__:
    from . import vector_retail as retail
else:
    import vector_retail as retail

ce, uc, check, regs = retail.ce, retail.uc, retail.check, retail.REG
BASE, SP, LEDGER = retail.BASE, retail.SP, retail.LEDGER
STACK = ce.SP-ce.PAGE
ENTRY = BASE+retail.caller.BATCH
RESUME = BASE+retail.caller.ADAPTER+72*4


def read_regs(cpu):
    return dict(zip(regs, cpu.reg_read_batch(list(regs.values())), strict=True))


def blocks(address, data):
    # The adapter bounds each individual transfer to at most one MiB.
    n = 1 << 20
    return [(address+i, data[i:i+n]) for i in range(0, len(data), n)]


def incoming(r, stack, bounds, prefix):
    def load(addr, n):
        i = addr-STACK
        check(0 <= i and i+n <= len(stack), "descriptor outside stack")
        return stack[i:i+n]

    check(r["sp"] == SP-368 and r["x30"] == RESUME and r["x0"] == LEDGER and
          load(LEDGER, 96) == prefix, "wrong incoming batch state")
    lo, hi = bounds
    for j, (origin, stride) in enumerate(zip(ce.BASES, ce.STRIDE, strict=True)):
        p = r["x"+str(j+1)] if j < 7 else int.from_bytes(load(SP-368, 8), "little")
        check(load(p, 16) == ce.pack(origin+lo*stride, hi-lo), "wrong retail descriptor")


def boundary(sail, other, actual, expected):
    check(sail.keys() == other.keys() == regs.keys(), "missing caller register")
    for name in regs:
        check(sail[name] == other[name], "different retail caller "+name)
    check(len(actual) == len(expected), "missing retail object")
    for i, (a, b) in enumerate(zip(actual, expected, strict=True)):
        check(a == b, "different retail bytes at object "+str(i))


def run_until(cpu, pc, stop, limit):
    # Entry and return swap roles on successive calls. A block translated
    # with a different exit address can otherwise run past the next stop.
    cpu.ctl_flush_tb()
    cpu.emu_start(pc, stop, count=limit)
    check(cpu.reg_read(regs["pc"]) == stop, f"missed caller boundary {stop:#x}")


def audit(machine, data):
    retail.caller._canonical(data)
    columns, prefixes = retail.fixture()
    desc = b"".join(ce.pack(ce.ROWS, p, ce.ROWS) for p in ce.BASES)
    stack = bytes([0x5a])*ce.PAGE
    objects = [(STACK, stack), (ce.RESULT, ce.POISON), (ce.CAPTURE, ce.pack(ce.HEADER)),
               (ce.HEADER, desc), (BASE, data)]
    payload = []
    cpu = uc.Uc(uc.UC_ARCH_ARM64, uc.UC_MODE_ARM)
    cpu.ctl_set_cpu_model(retail.UC_CPU_ARM64_MAX)
    cpu.mem_map(BASE, 0x84000, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    cpu.mem_map(STACK, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    cpu.mem_map(ce.RESULT+96-ce.PAGE, ce.PAGE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    for addr in (ce.HEADER, ce.CAPTURE):
        cpu.mem_map(addr, ce.PAGE, uc.UC_PROT_READ)
    for origin, end, col in zip(ce.BASES, ce.TOPS, columns, strict=True):
        start = origin-origin%ce.PAGE
        cpu.mem_map(start, end-start, uc.UC_PROT_READ)
        payload.extend(blocks(origin, col))
    for addr, value in objects+payload:
        cpu.mem_write(addr, value)
    r = dict.fromkeys(regs, 0)
    r.update(x0=ce.CAPTURE, x8=ce.RESULT, x30=ce.RETURN, sp=SP,
             x18=0x12345678, pc=BASE+retail.caller.THUNK)
    cpu.reg_write_batch([(regs[k], v) for k, v in r.items()])
    install = objects+payload
    stops = []
    for i in range(len(ce.RANGES)+1):
        done = i == len(ce.RANGES)
        stop = ce.RETURN if done else ENTRY
        observed = objects+payload if done else objects
        reads = [(addr, len(value)) for addr, value in observed]
        steps, sail, memory = machine.run(r["pc"], stop, 1024, r, install, reads)
        check(0 < steps < 1024 and sail["pc"] == stop and sail["x18"] == 0x12345678,
              "wrong retail continuation")
        run_until(cpu, r["pc"], stop, 1024)
        boundary(sail, read_regs(cpu), memory, [cpu.mem_read(a, n) for a, n in reads])
        check(memory[2:] == [v for a, v in observed[2:]], "changed input or code")
        stops.append(dict(steps=steps, pc=hex(stop), stack_sha256=sha256(memory[0]).hexdigest(),
                          registers_sha256=sha256(b"".join(sail[k].to_bytes(16, "little")
                                                           for k in sorted(regs))).hexdigest(),
                          ledger_sha256=sha256(prefixes[i]).hexdigest()))
        if done:
            parts = struct.unpack("<12Q", prefixes[-1])
            want = ce.pack(*(parts[j] for j in (2, 1, 4, 3, 6, 5, 9, 8, 0, 7, 11, 10)))
            check(sail["sp"] == SP and memory[1] == want, "wrong retail publication")
            break
        incoming(sail, memory[0], ce.RANGES[i], prefixes[i])
        check(memory[1] == ce.POISON, "early result publication")
        lo, hi = ce.RANGES[i]
        run_until(cpu, ENTRY, RESUME, 10000+300*(hi-lo))
        r = read_regs(cpu)
        check((r["pc"], r["sp"], r["x18"], r["x0"], r["x1"]) ==
              (RESUME, SP-368, 0x12345678, hi-lo, 0), "wrong linked return")
        stack = bytes(cpu.mem_read(STACK, ce.PAGE))
        offset = LEDGER-STACK
        expected = bytearray(memory[0])
        expected[offset:offset+96] = prefixes[i+1]
        check(stack[1088:] == expected[1088:] and cpu.mem_read(ce.RESULT, 96) == ce.POISON,
              "wrong ledger or changed caller frame")
        install = [(STACK, stack)]
    return dict(image_sha256=sha256(data).hexdigest(), slide=hex(retail.SLIDE), seed=hex(retail.SEED),
                batch_engine="Unicorn "+uc.__version__, rows=ce.ROWS, batch_calls=len(ce.RANGES),
                caller_steps=sum(s["steps"] for s in stops), boundaries=stops,
                column_bytes=sum(map(len, columns)), totals=retail.EXPECTED)
