"""Compare branch state in the unmodified C snapshot and two local stub edits."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess

if __package__:
    from .path_evidence import check
else:
    from path_evidence import check

MASK = (1 << 64) - 1

PROBE = r'''
#define main adapter_main
#include "vector_sail.c"
#undef main
#include "kind.h"
extern bool z__BranchTaken, zHaveBRBExt(unit), zHaveStatisticalProfiling(unit);
extern enum zBranchType zBranchtypetaken;
extern bool zSPESamplePreviousBranchAddressValid, zSPESampleInFlight, z__last_branch_valid;
extern bool zStatisticalProfilingEnabled(unit), zBranchRecordAllowed(uint64_t);
extern uint64_t zBTypeNext;
extern struct zCTIDEVCTL_Type {uint64_t zbits;} zCTIDEVCTL;
extern struct zEDECR_Type {uint64_t zbits;} zEDECR;
extern uint64_t z_get_CTIDEVCTL_Type_RCE(struct zCTIDEVCTL_Type);
extern uint64_t z_get_EDECR_Type_RCE(struct zEDECR_Type);
extern bool zHaveDoPD(unit), zHaveGCS(unit), zGCSPCREnabled(uint64_t);

int main(void) {
    boot();
    require_ok(zHaveBRBExt(UNIT) && zHaveStatisticalProfiling(UNIT), "feature bits");
    require_ok(!zStatisticalProfilingEnabled(UNIT) && !zSPESampleInFlight, "sampling");
    require_ok(!zBranchRecordAllowed(zPSTATE.zEL), "branch recording");
    require_ok(!(zHaveGCS(UNIT) && zGCSPCREnabled(zPSTATE.zEL)), "guarded control stack");
    require_ok(!(zHaveDoPD(UNIT) ? z_get_CTIDEVCTL_Type_RCE(zCTIDEVCTL)
                                 : z_get_EDECR_Type_RCE(zEDECR)), "reset catch enabled");
    require_ok(!zSPESamplePreviousBranchAddressValid && z__BranchTaken, "boot state");
    bool last = z__last_branch_valid;
    uint64_t pc, word, flags, reg, value, link, next, written;
    int kind, taken;
    unsigned long long count=0, jumps=0, different=0;
    enum zBranchType initial = zBranchtypetaken;
    require_ok(initial == (ALIGNED ? zBranchType_RESET : zBranchType_DIRCALL), "boot branch type");
    unsigned long long start[33], words[29][3];
    unsigned char stack[4096], header[192], pointer[8], dest[96];
    receive(start, sizeof start);
    receive(stack, sizeof stack);
    receive(header, sizeof header);
    receive(pointer, sizeof pointer);
    receive(dest, sizeof dest);
    receive(words, sizeof words);
    z_PC = start[0];
    for (int i=0; i<31; i++) *gprs[i] = start[i+1];
    zSP_EL0 = start[32];
    for (int i=0; i<32; i++) mpz_set_ui(*z_Z.data[i].bits,0);
    for (int i=0; i<4096; i++) write_mem(0x30ffff000ULL+i, stack[i]);
    for (int i=0; i<192; i++) write_mem(0x320002000ULL+i, header[i]);
    for (int i=0; i<8; i++) write_mem(0x320000000ULL+i, pointer[i]);
    for (int i=0; i<96; i++) write_mem(0x330000fa0ULL+i, dest[i]);
    for (int j=0; j<29; j++)
        for (int k=0; k<4; k++) write_mem(words[j][0]+k,(words[j][1]>>(8*k))&255);
    unsigned prefix_mask = 0;
    for (int j=0; j<29; j++) {
        require_ok(z_PC == words[j][0], "entry PC");
        zstep_model(UNIT);
        require_ok(!have_exception && !zPSTATE.zEL && z_PC == words[j][2], "entry successor");
        bool branch = j==6 || j==26 || j==28;
        require_ok(z__BranchTaken == branch, "entry branch");
        if (branch) last = false;
        require_ok(!zSPESamplePreviousBranchAddressValid && z__last_branch_valid == last,
                   "entry record state");
        enum zBranchType expected = j==28 ? zBranchType_DIR :
                                     j>=6 ? zBranchType_DIRCALL : zBranchType_UNKNOWN;
        if (expected != zBranchtypetaken) prefix_mask |= 1U<<j;
        require_ok(ALIGNED || zBranchtypetaken == zBranchType_DIRCALL, "old entry kind");
    }
    require_ok(prefix_mask == (ALIGNED ? 0U : 0x1000003fU), "entry branch register");
    int prefix_kind = zBranchtypetaken;
    bool reset = false;
    while (1) {
        unsigned long long row[10];
        size_t n = fread(row, sizeof(row[0]), 10, stdin);
        if (!n && feof(stdin)) break;
        require_ok(n == 10, "short case");
        pc=row[0]; word=row[1]; flags=row[2]; reg=row[3]; value=row[4];
        link=row[5]; next=row[6]; written=row[7]; kind=row[8]; taken=row[9];
        require_ok(reg < 30 && flags < 16 && 0 <= kind && kind <= 2, "operand");
        z_PC = pc;
        *gprs[reg] = value;
        *gprs[30] = link;
        zPSTATE.zN=(flags>>3)&1; zPSTATE.zZ=(flags>>2)&1;
        zPSTATE.zC=(flags>>1)&1; zPSTATE.zV=flags&1;
        zBranchtypetaken = zBranchType_UNKNOWN;
        z__BranchTaken = true;
        zSPESamplePreviousBranchAddressValid = true;
        z__last_branch_valid = true;
        for (int i=0;i<4;i++) write_mem(pc+i,(word>>(8*i))&255);
        zstep_model(UNIT);
        require_ok(!have_exception && !zPSTATE.zEL && !zPSTATE.znRW, "exception");
        require_ok(z_PC == next && *gprs[30] == written, "PC or link");
        require_ok(z__BranchTaken == taken, "taken flag");
        require_ok(kind != 2 || !zBTypeNext, "return type");
        require_ok(zSPESamplePreviousBranchAddressValid == !taken, "SPE previous target");
        require_ok(z__last_branch_valid == !taken, "last branch");
        enum zBranchType tag = kind==2 ? zBranchType_RET :
                             (kind==1 ? zBranchType_DIRCALL : zBranchType_DIR);
        enum zBranchType wanted = taken ? tag : zBranchType_UNKNOWN;
        different += zBranchtypetaken != wanted;
        require_ok(zBranchtypetaken == (ALIGNED ? wanted : zBranchType_UNKNOWN), "hint");
        if (!taken && !reset) {
            zBranchtypetaken = zBranchType_RESET;
            z_PC = pc;
            zstep_model(UNIT);
            require_ok(z_PC == next && !have_exception && !z__BranchTaken, "reset continuation");
            require_ok(zBranchtypetaken == (ALIGNED ? zBranchType_UNKNOWN : zBranchType_RESET),
                       "reset register");
            reset = true;
        }
        count++;
        jumps += taken;
    }
    require_ok(reset, "missing reset case");
    printf("{\"prefix_kind\":%d,\"prefix_mask\":%d,\"reset\":true,\"initial\":%d,\"cases\":%llu,\"taken\":%llu,\"different\":%llu}\n",
           prefix_kind,prefix_mask,(int)initial,count,jumps,different);
    model_fini();
    return 0;
}
'''


def scenarios(requests):
    for pc, word, _, _, tag, args in requests:
        if tag not in range(1, 6):
            continue
        link = 0x340000000
        for i in range(16 if tag == 2 else 2 if tag in (1, 3) else 1):
            reg = value = flags = 0
            kind = 128
            if tag == 1:
                width, zero, delta, reg = args
                value = i * ((1 << width) - 1)
                taken = (value == 0) == bool(zero)
            elif tag == 2:
                flags = i
                cond, delta = args
                zero, carry = bool(i & 4), bool(i & 2)
                base = {0: zero, 1: carry, 4: carry and not zero}[cond // 2]
                taken = base != bool(cond % 2)
            elif tag == 3:
                bit, nonzero, width, delta, reg = args
                check(nonzero == 1 and width == 32, "test encoding")
                value = i << bit
                taken = bool(i)
            elif tag == 4:
                kind, delta = args
                taken = True
            else:
                check(args == [130, 0, 30, 0, 0, 1], "return encoding")
                kind, delta, taken = 130, link-pc, True
            target = (pc + (delta if taken else 4)) & MASK
            yield (pc, word, flags, reg, value, link, target,
                   pc + 4 if kind == 129 else link, kind - 128, int(taken))


def aligned(text):
    """Version-specific experiment on a disposable file. No changes to the pin."""
    head = "unit zcbz314548;\n  zcbz314548 = UNIT;"
    reset = "zBranchTaken = zBranchType_UNKNOWN;"
    check(text.count(head) == text.count(reset) == 1, "branch edits are ambiguous")
    return text.replace(head, head + "\n  zBranchtypetaken = zhint;").replace(
        reset, "zBranchtypetaken = zBranchType_UNKNOWN;")


def entry(piece, requests):
    """Encode the authenticated initial state and 29 consecutive PC/word pairs."""
    from struct import pack
    pattern = r"def initial : State := ⟨(0x\w+), fun i => \[([^\]]+)\]\[i\]\?\.getD 0,\s*(0x\w+), (0x\w+), 0, 0, 0⟩"
    (first, gprs, stack, dest), = re.findall(pattern, piece)
    regs = [int(x, 16) for x in gprs.split(", ")]
    check(len(regs) == 65 and not any(regs[32:]), "nonzero flags or vectors")
    pc = int(first, 16)
    raw = pack("<33Q", pc, *regs[:32]) + int(stack, 16).to_bytes(4096, "little")
    for field, n in (("header", 192), ("pointer", 8)):
        value, = re.findall(r"def "+field+r" : Nat := (0x\w+)", piece)
        raw += int(value, 16).to_bytes(n, "little")
    raw += int(dest, 16).to_bytes(96, "little")
    words = {p: w for p, w, *_ in requests}
    rows = re.findall(r"^  \(\d+,(0x[0-9a-f]+)\)", piece, re.M)[:29]
    check(len(rows) == 29, "short entry")
    for row in rows:
        target = int(row, 16) & MASK
        word = (int(row, 16) >> 64) & 0xffffffff
        check(words[pc] == word, "prefix word changed")
        raw += pack("<3Q", pc, word, target)
        pc = target
    check(pc == 0x1001849a0, "changed branch destination")
    return raw


def probe(requests, piece, snapshot, runtime, gmp, work):
    from struct import pack
    if __package__:
        from . import vector_sail
    else:
        import vector_sail
    cases = list(scenarios(requests))
    raw = entry(piece, requests) + b"".join(pack("<10Q", *case) for case in cases)
    taken = sum(row[-1] for row in cases)
    check(len({c[0] for c in cases}) == 116, "incomplete site coverage")
    check(0 < taken < len(cases), "missing outcome")
    work.mkdir()
    vector_sail.prepare(snapshot, runtime, work)
    file = work/"armv9.c"
    orig = file.read_bytes()
    kind, = re.findall(rb"^enum zBranchType \{ [^{}\n]+ \};", orig, re.M)
    (work/"kind.h").write_bytes(kind + b"\n")
    (work/"probe.c").write_text(PROBE)
    gmp = gmp.resolve(strict=True)
    flags = ["clang", "-I", str(gmp/"include"), "-DHAVE_SETCONFIG"]
    result = {}
    for i, key in enumerate(("snapshot", "aligned")):
        text = orig if not i else aligned(orig.decode()).encode()
        file.write_bytes(text)
        subprocess.run(flags + ["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
        subprocess.run(flags + ["-O2", "-DALIGNED="+str(i), "-o", "probe", "probe.c", "armv9.o",
                               *(k for k in vector_sail.LIB if k.endswith(".c")),
                               "-L", str(gmp/"lib"), "-lgmp", "-lz"], cwd=work, check=True)
        output = json.loads(subprocess.check_output([work.resolve()/"probe"], cwd=work, input=raw))
        check(output["cases"] == len(cases) and output["taken"] == taken
              and output["different"] == (0 if i else taken), "unexpected branch observations")
        result[key] = dict(output, sha256=sha256(text).hexdigest())
    return result
