"""Interpret the linked destructor with an already resolved free slot.

These are synthetic entry states for the four incoming calls. The two
landing pads and reservation failure need not reach every ownership mask
in the Rust program. Model free as consuming one live allocation, retaining
the callee-saved bank and SP, and replacing volatile registers. Heap reads
are forbidden. The header, save area and returned PC must agree with an
independent prediction from the original mask.
"""
if __package__:
    from .arm import require, signed
else:
    from arm import require, signed

MASK = (1 << 64)-1
STACK = 0x1_ffff_f000
EXTERNAL = 0x7_0000_4000


def _run(record, site, mask):
    # Vary the pages, register poison and vector lengths across callers.
    slide = (mask*3 + site["index"])*0x4000
    body, stub = record["entry"] + slide, record["free"]["start"] + slide
    slot = record["free"]["slot"] + slide
    start, stop = site["pc"] + slide - 4, site["link"] + slide
    framesize, off = (288, 8) if site["function"] == "scratch" else (768, 224)
    sp = STACK - 16*mask
    headers = sp + off
    seed = mask + site["index"]*256

    def salt(i):
        return ((seed+i)*0x9e3779b97f4a7c15) & MASK

    mem = {sp+i: salt(64+i) for i in range(0, framesize, 8)}
    owners, loads = [], []
    for c in range(8):
        # A dangling pointer may coincide with another dangling pointer.
        # Use non-overlapping one-MiB windows for the actual allocations.
        live = mask >> c & 1
        cap = live * (1, 65535, 3, 257)[(c+site["index"]) % 4]
        ptr = (0x1_0200_0000 + ((5*c + mask) % 8)*0x100000 if live
               else (1 if c in (0, 7) else 8))
        a = headers + 24*c
        mem[a], mem[a+8] = cap, ptr
        mem[a+16] = (0, cap, cap//2)[(mask+c) % 3]
        loads.append(a)
        if live:
            owners.append((c, ptr))
            loads.append(a+8)
    original = mem.copy()
    regs = [salt(i) for i in range(31)] + [sp]
    bank = regs.copy()
    visits, reads, releases = [], [], []
    allocated = {p: c for c, p in owners}
    pc = start
    branch = None
    for _ in range(80):
        if pc == stop:
            break
        if start <= pc < start+8:
            w = site["words"][(pc-start)//4]
        elif body <= pc < body+4*len(record["words"]):
            i = (pc-body)//4
            w = record["words"][i]
            visits.append(i)
        elif stub <= pc < stub+12:
            w = record["free"]["words"][(pc-stub)//4]
        else:
            raise ValueError("unexpected release PC")
        nxt = pc+4
        d, n = w & 31, w >> 5 & 31
        if w >> 22 == 0x91000000 >> 22 and d != 31:  # ADD immediate
            regs[d] = (regs[n] + (w >> 10 & 4095)) & MASK
        elif w >> 21 == 0xaa000000 >> 21 and n == 31 and w >> 10 & 63 == 0 and d != 31:
            # MOV (ORR with XZR, no shift)
            src = w >> 16 & 31
            regs[d] = 0 if src == 31 else regs[src]
        elif w >> 24 == 0xb4:  # CBZ X
            if d == 31 or regs[d] == 0:
                nxt = pc + 4*signed(w >> 5 & 0x7ffff, 19)
        elif w >> 22 == 0xf9400000 >> 22 and d != 31:  # LDR X
            addr = regs[n] + 8*(w >> 10 & 4095)
            if stub <= pc < stub+12:
                require(addr == slot, "wrong lazy slot")
                regs[d] = EXTERNAL
            else:
                require(headers <= addr < headers+192 and addr in mem, "header address")
                reads.append(addr)
                regs[d] = mem[addr]
        elif (w & 0xffc00000) in (0xa9800000, 0xa9000000, 0xa9400000, 0xa8c00000):
            # STP pre-index/offset, LDP offset/post-index
            imm = 8*signed(w >> 15 & 127, 7)
            mode = w >> 23 & 3
            addr = regs[n] + (0 if mode == 1 else imm)
            require(n == 31 and sp-32 <= addr <= sp-16 and addr % 16 == 0, "save address")
            for a, r in ((addr, d), (addr+8, w >> 10 & 31)):
                require(r != 31, "invalid save register")
                if w >> 22 & 1:
                    require(a in mem, "read before save")
                    regs[r] = mem[a]
                else:
                    require(a not in mem, "repeated spill")
                    mem[a] = regs[r]
            if mode != 2:
                regs[n] += imm
        elif w >> 26 in (5, 0x25):  # B or BL
            if w >> 31:
                regs[30] = nxt
            nxt = pc + 4*signed(w & 0x3ffffff, 26)
            if nxt == stub:
                branch = (pc-body)//4
        elif w & 0x9f000000 == 0x90000000 and d != 31:  # ADRP
            page = signed((w >> 5 & 0x7ffff)*4 + (w >> 29 & 3), 21)
            regs[d] = (pc & ~4095) + 4096*page
        elif w & 0xfffffc1f == 0xd61f0000:  # BR to free
            require(regs[n] == EXTERNAL and branch is not None, "wrong external target")
            require(len(releases) < len(owners), "extra release")
            col, ptr = owners[len(releases)]
            require(regs[0] == ptr and allocated.pop(regs[0], None) == col, "release order or pointer")
            last = col == 7
            require(branch == (37 if last else 7+4*col), "release site")
            require(regs[31] == (sp if last else sp-32), "external SP")
            require(regs[30] == (stop if last else body+4*(branch+1)), "external link")
            if last:
                require(regs[19:30] == bank[19:30], "tail bank")
            else:
                require(regs[19] == headers and regs[29] == sp-16, "live frame")
            nxt = regs[30]
            releases.append(col)
            branch = None
            # Destroy argument and scratch registers, LR and dead stack.
            # X18 is platform-reserved. The next header must be found via X19.
            for r in (*range(18), 30):
                regs[r] = salt(1000+32*col+r)
            if last:
                for a in range(sp-32, sp, 8):
                    mem.pop(a, None)
        elif w & 0xfffffc1f == 0xd65f0000:  # RET
            nxt = regs[n]
        else:
            raise ValueError("unsupported release opcode")
        pc = nxt
    require(pc == stop, "missing release return")
    require(not allocated, "missing release")
    require(reads == loads, "header read trace")
    require(regs[19:30] == bank[19:30] and regs[31] == sp, "restored bank")
    require({a: v for a, v in mem.items() if a >= sp} == original, "changed caller bytes")
    return visits, releases, len(reads)


def check(record):
    visits = [0]*len(record["words"])
    released = [0]*8
    instructions, reads, cases = 0, 0, 0
    for site in record["sites"]:
        for mask in range(256):
            trace, freed, count = _run(record, site, mask)
            cases += 1
            instructions += len(trace)
            reads += count
            for i in trace:
                visits[i] += 1
            for c in freed:
                released[c] += 1
    require(cases == 1024 and released == [512]*8 and reads == 12288, "incomplete release masks")
    require(len(visits) == 41 and all(visits), "incomplete release coverage")
    return {"cases": cases, "masks_per_site": 256, "header_reads": reads, "body_instructions": instructions,
            "visits": visits, "frees": sum(released), "by_column": released, "tail_calls": released[-1],
            "direct_returns": cases - released[-1]}


def controls(record):
    """Run changed words only in the interpreter, bypassing the image checks."""
    labels = []

    def reject(label, mask, reason, i, bit, *, code="body", caller=0):
        site = record["sites"][caller]
        candidate = record.copy()
        if code == "stub":
            candidate["free"] = record["free"].copy()
            target = candidate["free"]
        elif code == "caller":
            site = target = site.copy()
        else:
            target = candidate
        target["words"] = target["words"].copy()
        target["words"][i] ^= 1 << bit
        try:
            _run(candidate, site, mask)
        except ValueError as exc:
            require(str(exc) == reason, f"wrong rejection for {label}: {exc}")
            labels.append("execution " + label)
        else:
            raise ValueError("accepted changed release " + label)

    for c, block in enumerate(record["blocks"]):
        # Flip the LDR immediate's low bit. The altered pointer reads
        # either the length or the capacity depending on column parity.
        i = 4+4*c
        reject(f"capacity {c}", 0, "header read trace" if c % 2 else "extra release", i, 10)
        reject(f"skip {c}", 0, "extra release", i+1, 5)
        reject(f"pointer {c}", 1 << c, "release order or pointer", i+2, 10)
        reject(f"link {c}", 1 << c, "external link", block["site"], 31)
    for k, site in enumerate(record["sites"]):
        reject(f"caller offset {site['index']}", 0, "header address", 0, 10, code="caller", caller=k)
        reject(f"caller link {site['index']}", 0, "unexpected release PC", 1, 31, code="caller", caller=k)
    reject("stub page", 255, "wrong lazy slot", 0, 29, code="stub")
    reject("stub offset", 255, "wrong lazy slot", 1, 10, code="stub")
    reject("stub register", 255, "wrong external target", 2, 5, code="stub")
    reject("register save", 0, "restored bank", 0, 0)
    reject("frame pointer", 1, "live frame", 2, 10)
    reject("tail restore", 128, "tail bank", 35, 0)
    reject("return restore", 127, "restored bank", 39, 0)
    reject("return address", 0, "unexpected release PC", 40, 6)
    return labels
