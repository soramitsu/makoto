"""Check the ARM64 Norito UTF-8 decoder on the linked library image.

The vector block interpreter uses independent symbolic byte lanes. Finite
scalar classifications are checked exhaustively at each control cutpoint.
"""
import argparse
import json
from pathlib import Path
import struct
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_binding import binding_digest

from crc16 import Offset, add, logic_mask, signed, require, VerificationError
from macho import Image, linkage


def expr(op, a, b):
    # Canonicalize only identities that hold for all unsigned byte operands.
    if op in ("and", "or", "xor"):
        if a == b:
            return 0 if op == "xor" else a
        if repr(a) > repr(b):
            a, b = b, a
    return op, a, b


def lanes(name, n=16):
    return tuple((name,i) for i in range(n))


def spec_flags(p, b):
    cont = lambda x: 0x80 <= x < 0xc0
    return (int(p >= 0xc0 and not cont(b)) + 2*int(p < 0x80 and cont(b))
            + 4*int(p == 0xe0 and 0x80 <= b < 0xa0)
            + 8*int(p == 0xed and 0xa0 <= b < 0xc0)
            + 16*int(p in (0xc0,0xc1) and cont(b))
            + 32*int((p == 0xf0 or p >= 0xf5) and 0x80 <= b < 0x90)
            + 64*int(p >= 0xf4 and 0x90 <= b < 0xc0)
            + 128*int(cont(p) and cont(b)))


class Routine:
    def __init__(self, address, code):
        self.base = address
        self.words = struct.unpack("<" + "I" * (len(code)//4), code)
        self.seen = set()

    def get(self, pc):
        require(pc % 4 == 0 and 0 <= pc < 4*len(self.words), "invalid UTF-8 program counter")
        self.seen.add(pc)
        return self.words[pc//4]

    def fixed(self, pc, words):
        # These are audited straight-line ABI, branch or pointer operations.
        # Arithmetic/data decisions are checked separately by interpretation.
        for i,w in enumerate(words):
            require(self.get(pc+4*i)==w, f"unexpected instruction at +0x{pc+4*i:x}")


class ShiftedRoutine:
    """Interpret an unchanged block at its linked address after block reordering."""
    def __init__(self, routine, delta):
        self.routine = routine
        self.delta = delta
        self.base = routine.base + delta

    def get(self, pc):
        return self.routine.get(pc + self.delta)

    def fixed(self, pc, words):
        self.routine.fixed(pc + self.delta, words)


class Simd:
    def __init__(self, routine, image):
        self.routine = routine
        self.image = image
        self.v = {}
        self.x = {}
        self.data = ()
        self.reads = []

    def vector(self, pc):
        op = self.routine.get(pc)
        rd, rn, rm = op&31, (op>>5)&31, (op>>16)&31
        key = op & 0xffe0fc00
        if op & 0x9f000000 == 0x90000000:
            imm = signed(((op>>5 & 0x7ffff)<<2) | ((op>>29)&3),21)
            self.x[rd] = ((self.routine.base+pc) & ~4095) + 4096*imm
        elif op & 0xffc00000 == 0x3dc00000:  # LDR Qt, [Xn,#imm*16]
            addr = self.x[rn] + 16*((op>>10)&4095)
            self.v[rd] = tuple(self.image.read(addr,16))
        elif op & 0xfff8ffe0 == 0x6f00e400 and not (op & 0x700e0):  # MOVI.2D #0
            self.v[rd] = (0,)*16
        elif op & 0xfff8fc00 == 0x4f00e400:  # MOVI.16B #imm8
            imm = ((op>>16)&7)*32 + ((op>>5)&31)
            self.v[rd] = (imm,)*16
        elif op & 0xffc00000 == 0xad400000:  # LDP Qt, Qt2, [Xn,#imm*16]
            offset = self.x[rn]+signed((op>>15)&127,7)*16
            require(0 <= offset <= len(self.data)-32, "paired vector read escapes block")
            self.v[rd] = self.data[offset:offset+16]
            self.v[(op>>10)&31] = self.data[offset+16:offset+32]
            self.reads.append((offset,32))
        elif op & 0xffe00c00 == 0x3cc00400:
            offset = self.x[rn]
            require(0 <= offset <= len(self.data)-16, "vector read escapes block")
            self.v[rd] = self.data[offset:offset+16]
            self.x[rn] += signed((op>>12)&511,9)
            self.reads.append((offset,16))
        elif op & 0xffe08400 == 0x6e000000:  # EXT
            i = (op>>11)&15
            self.v[rd] = (self.v[rn] + self.v[rm])[i:i+16]
        elif op & 0xfff8fc00 == 0x6f080400:  # USHR.16B (immh=0001)
            shift = 16 - ((op >> 16)&15)
            self.v[rd] = tuple(expr("shr", a, shift) for a in self.v[rn])
        elif key == 0x4e000000:  # single 16-byte TBL
            table = self.v[rn]
            require(all(isinstance(x,int) for x in table), "symbolic lookup table")
            # ARM returns zero for an out-of-range index. The verified
            # expressions index only by the high or low nibble of a byte.
            self.v[rd] = tuple(expr("tbl",table,x) for x in self.v[rm])
        elif key in (0x4e201c00,0x4ea01c00,0x6e201c00,0x6e203400):
            kind = {0x4e201c00:"and",0x4ea01c00:"or",0x6e201c00:"xor",0x6e203400:"hi"}[key]
            self.v[rd] = tuple(expr(kind,a,b) for a,b in zip(self.v[rn],self.v[rm],strict=True))
        elif op & 0xfffffc00 == 0x6e30a800:  # UMAXV Bd,Vn.16B zeroes all higher bits
            self.v[rd] = (("max",self.v[rn]),)+(0,)*15
        elif op & 0xfffffc00 == 0x1e260000:  # FMOV Wd,Sn
            self.x[rd] = ("le32", self.v[rn][:4])
        else:
            raise VerificationError(f"unsupported SIMD instruction {op:08x} at +{pc:x}")

    def run(self,start,end):
        for pos in range(start,end,4):
            self.vector(pos)
        require(all(r not in self.v for r in range(8,16)) and
                all(r not in self.x for r in range(19,32)), "callee-saved clobber")


def check_vector(r, image, imports):
    # The 64-byte fast scan takes a skip only if every byte is ASCII. The
    # top bit of max(16 lanes) is set iff some lane's top bit is set; the
    # top bit of OR factors the same way across its independent operands.
    a = Simd(r,image)
    a.data = lanes("data",64)
    a.x[1] = 0
    a.run(0x7c,0x98)
    require(a.reads == [(0,32),(32,32)] and a.x[1] == 0, "wrong ASCII load set")
    out = tuple(expr("or",expr("or",a.data[i+48],a.data[i+32]),
                      expr("or",a.data[i+16],a.data[i])) for i in range(16))
    require(a.x[8] == ("le32",(("max",out),0,0,0)), "incorrect ASCII maximum")
    # TBNZ W8,#7,classify; else advance by 64 and repeat while n>=64.
    r.fixed(0x98,[0x373801e8,0x91010021,0xd1010042,0xf101005f,0x54fffea2])

    init = Simd(r,image)
    init.run(0xd4,0x104)
    require(init.v[16] == init.v[20] == (0,)*16, "nonzero initial errors or history")
    tables = [init.v[i] for i in (18,19,17)]
    hi,lo,cur=tables
    for p in range(256):
        for b in range(256):
            require(hi[p>>4]&lo[p&15]&cur[b>>4] == spec_flags(p,b), "wrong native pair table")
    history, block, prior = lanes("prev"), lanes("current"), lanes("error")
    stream = history+block
    expected = []
    for i,b in enumerate(block):
        one,two,three=stream[15+i],stream[14+i],stream[13+i]
        high = expr("tbl",hi,expr("shr",one,4))
        low = expr("tbl",lo,expr("and",one,15))
        current = expr("tbl",cur,expr("shr",b,4))
        pair = expr("and", expr("and",low,high), current)
        far = expr("and",expr("or",expr("hi",two,0xdf),expr("hi",three,0xef)),128)
        expected.append(expr("or",prior[i],expr("xor",pair,far)))
    expected = tuple(expected)
    v = Simd(r,image)
    v.data = block
    v.x[1]=0
    v.v = {**init.v,16:prior,20:history}
    v.run(0x104,0x150)
    require(v.v[16] == expected and v.v[20] == block, "UTF-8 SIMD transition")
    require(v.x[1] == 16 and v.reads == [(0,16)], "incorrect UTF-8 vector advance")
    require(all(v.v[i]==init.v[i] for i in (0,1,2,3,17,18,19)), "clobbered classifier constant")
    r.fixed(0x150,[0xd1004042,0xf1003c5f,0x54fffd68])

    # Set the 16 bytes of tail scratch to zero. For n=0 skip the call.
    # Otherwise pass (FP-16, cursor, n), n<16. Preserve all six live SIMD
    # values across libc memcpy, whose ABI is allowed to clobber scratch.
    # Stack slots are disjoint: four 16-byte spills at SP+0..63, the error
    # vector at SP+64..79, and output tail at SP+96..111.
    r.fixed(0x15c,[0x6f00e400,0x3c9f03a0,0xb4000142,0xd10043a0,
                   0x3c9d03b0,0xad0147f2,0xad004ff4])
    bl=r.get(0x178)
    require(bl>>26==0b100101 and imports.get(r.base+0x178+4*signed(bl&0x3ffffff,26))=="_memcpy",
            "unverified UTF-8 tail call")
    r.fixed(0x17c,[0xad404ff4,0xad4147f2,0x3cdd03b0,0x3cdf03a0])
    # All symbolic tail lanes suffice for every prefix of 0..15 input bytes
    # followed by zeros. The first zero rejects a truncated pending sequence.
    t = Simd(r,image)
    t.v = {16:prior,20:history,0:block,**dict(zip((18,19,17),tables))}
    t.run(0x18c,0x1e8)
    require(t.x[8] == ("le32",(("max",expected),0,0,0)), "wrong final UTF-8 lane reduction")
    # TST W8,#0xff; CSET W0,EQ: return exactly that all lanes are zero.
    r.fixed(0x1e8,[0x72001d1f,0x1a9f17e0,0xa9477bfd,0x910203ff,0xd65f03c0])


class Scalar:
    def __init__(self,routine,registers,data):
        self.routine = routine
        self.x = dict(registers)
        self.x.update({0:1,8:1})  # live success result and constant tail base
        self.data = data
        self.flags = None

    def cond(self, cc):
        n,z,c,v = self.flags
        return {1:not z, 3:not c, 8:c and not z, 9:not c or z, 10:n==v}[cc]

    def math(self,a,b,width,subtract):
        mask = (1<<width)-1
        a &= mask
        b &= mask
        raw = a-b if subtract else a+b
        val=raw&mask
        sa,sb,sv=signed(a,width),signed(b,width),signed(val,width)
        overflow=(sa>=0) != (sv>=0) and ((sa>=0)!=(sb>=0) if subtract else (sa>=0)==(sb>=0))
        self.flags = (sv<0, val==0, a>=b if subtract else raw>mask, overflow)
        return val

    def byte(self,reg):
        addr=self.x[reg]
        require(isinstance(addr,Offset) and addr.name=="input" and
                0<=addr.delta<len(self.data),"scalar read outside live bytes")
        return self.data[addr.delta]

    def step(self, pc):
        w = self.routine.get(pc)
        rd,rn,rm = w&31,(w>>5)&31,(w>>16)&31
        imm=(w>>10)&4095
        k=w&0xffc00000
        if w&0xffe00c00==0x38c00400:
            require(rd!=rn and rd!=31 and rn!=31,"invalid signed-byte postindex")
            value = self.byte(rn)
            self.x[rd] = signed(value,8)&0xffffffff
            self.x[rn] = add(self.x[rn],signed((w>>12)&511,9))
        elif k==0x39400000:
            require(imm==0 and rd!=31,"unsupported scalar byte address")
            self.x[rd]=self.byte(rn)
        elif k in (0xd1000000,0x51000000):
            require(rd!=31,"write to SP in scalar decoder")
            self.x[rd]=(self.x[rn]-imm)&((1<<(64 if w>>31 else 32))-1)
        elif k in (0x31000000,0x71000000,0xf1000000):
            val=self.math(self.x[rn],imm,64 if w>>31 else 32,k!=0x31000000)
            if rd!=31:self.x[rd]=val
        elif w&0xffe0fc00==0xeb000000:  # SUBS Xd,Xn,Xm, LSL #0
            val=self.math(self.x[rn],self.x[rm],64,True)
            if rd!=31:self.x[rd]=val
        elif w&0xff800000==0x12000000:
            self.x[rd]=self.x[rn]&logic_mask(w)
        elif w&0xff000010==0x54000000:
            if self.cond(w&15):
                return pc+4*signed((w>>5)&0x7ffff,19)
        elif w&0xff000000==0x36000000: # TBZ Wt,#b,d
            if not ((self.x[rd]>>((w>>19)&31))&1):
                return pc+4*signed((w>>5)&0x3fff,14)
        elif w&0xffe00c00==0x9a800400:  # CSINC Xd,Xn,Xm,cond
            c=(w>>12)&15
            self.x[rd] = self.x[rn] if self.cond(c) else ((self.x[rm]+1)&((1<<64)-1))
        elif w&0xffe0ffff==0xaa0003ea or w&0xffe0ffff==0xaa0003ec: # MOV X10/12,Xm
            self.x[rd]=self.x[rm]
        elif w&0xfc000000==0x14000000:
            return pc+4*signed(w&0x3ffffff,26)
        else:
            raise VerificationError(f"unmodeled scalar instruction {w:08x} at +0x{pc:x}")
        return pc+4

    def run(self,start,stops):
        pc=start
        for _ in range(32):
            pc=self.step(pc)
            require(not any(r in self.x for r in range(19,32)), "scalar preserved-register clobber")
            if pc in stops:
                require(self.x[0]==1 and self.x[8]==1,"scalar clobbered loop invariant")
                return pc
        raise VerificationError("unproved scalar control transfer")


def check_scalar(r):
    p=Offset("input")
    # Counts in [1,15] cover every short scalar loop entry, including those
    # reached after the 64-byte ASCII fast scan. Advance one lead byte and
    # either accept ASCII, reject, or demand exactly the required suffix.
    for n in range(1,16):
        for lead in range(256):
            s=Scalar(r,{1:p,2:n},bytes([lead]))
            target=s.run(0x368,{0x364,0x418,0x39c})
            count=1+int(lead>=0xe0)+int(lead>=0xf0)
            expected=(0x364 if lead<128 else 0x39c if 0xc2<=lead<=0xf4 and count<n else 0x418)
            require(target==expected,"wrong lead classification or truncation")
            if target!=0x418:
                rem = n-1-(count if target==0x39c else 0)
                require(s.x[1]==add(p,1) and s.x[2]==rem, "incorrect scalar cursor or count")
            if target==0x39c:
                require(s.x[9]==count and s.x[10]==lead,"incorrect scalar lead or tail length")

    # No remaining-count value is provided to these blocks: the proof would
    # reject a newly introduced dependency on it. The data may take every
    # possible value, including non-continuations and improper second bytes.
    for lead in range(0xc2,0xf5):
        count=1+int(lead>=0xe0)+int(lead>=0xf0)
        for b in range(256):
            s=Scalar(r,{1:p,9:count,10:lead},bytes([b]))
            target=s.run(0x39c,{0x418,0x3f4})
            allowed= not ((lead==0xe0 and b<0xa0) or (lead==0xed and b>=0xa0) or
                          (lead==0xf0 and b<0x90) or (lead==0xf4 and b>=0x90))
            require((target==0x3f4)==allowed, "incorrect restricted second-byte range")
            require(2 not in s.x and s.x[1]==p and s.x[9]==count, "second-byte check clobbered live cursor")
            if target==0x3f4:
                require(s.x[10]==p and s.x[12]==count,"incorrect continuation loop entry")
    for count in (1,2,3):
        for b in range(256):
            s=Scalar(r,{10:p,12:count},bytes([b]))
            target=s.run(0x3f4,{0x418,0x3f4,0x360})
            expected=(0x418 if not 0x80<=b<0xc0 else 0x3f4 if count>1 else 0x360)
            require(target==expected,"incorrect continuation or loop edge")
            require(all(x not in s.x for x in (1,2,9)), "continuation clobbered outer cursor")
            if target!=0x418:
                require(s.x[10]==add(p,1) and s.x[12]==count-1,"incorrect continuation progress")
    # ADD X1,X1,X9 advances past precisely the checked suffix; CBZ X2
    # returns success at zero, otherwise the next lead is inside the range.
    r.fixed(0x360,[0x8b090021,0xb4000542])


def clone_instruction(reference, p, target, q, correspondence):
    """Match instruction semantics under a witnessed renaming of PCs."""
    w = reference.get(p)
    v = target.get(q)
    if w & 0x9f000000 == 0x90000000:  # ADRP: compare resolved pages and destination
        def page(pc, op):
            imm = signed(((op>>5 & 0x7ffff)<<2) | ((op>>29)&3),21)
            return (pc & ~4095) + 4096*imm
        require(v & 0x9f00001f == w & 0x9f00001f and
                page(reference.base+p,w)==page(target.base+q,v), "different UTF-8 table relocation")
        return
    branch = None
    if w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
        branch = 5,19
    elif w & 0x7e000000 == 0x36000000:
        branch = 5,14
    elif w & 0xfc000000 == 0x14000000:
        branch = 0,26
    if branch:
        shift,width = branch
        mask = ((1<<width)-1)<<shift
        edge = p + 4*signed((w&mask)>>shift,width)
        target_edge = q + 4*signed((v&mask)>>shift,width)
        require(w&~mask == v&~mask and correspondence.get(edge)==target_edge,
                "different condition or destination in UTF-8 clone")
    else:
        require(w==v, f"UTF-8 clone instruction mismatch at +0x{q:x}")


def check_words(image, core, entries, ref, imports, release):
    """The private eight-byte source scanner has the same native fast path.

    Its source precondition start <= end <= len excludes the fallback. This
    entry has a different callee-save set and a different frame layout.
    """
    fid = next(i for i,f in enumerate(core["fns"]) if f["name"]=={"module":"simdutf8","name":"utf8_words"})
    r=Routine(*entries[fid])
    epilogue=[0xa9497bfd,0xa9484ff4,0xa94757f6,0xa9465ff8,0x910283ff,0xd65f03c0]
    # Both layouts guard start <= end <= len before entering the native scan.
    # Optimizing away source checks changes register allocation and block positions.
    prologue = [0xd10283ff,0xa9065ff8,0xa90757f6,0xa9084ff4,0xa9097bfd,0x910243fd]
    if release:
        r.fixed(0,prologue + [0xaa0103f3,0xa9405815,0xeb010057,0x54000183,0xeb16005f,
                0x54000148,0xeb130042,0x540014a1,0x52800020,*epilogue])
        r.fixed(0x2c8,[0x8b1302a1])  # X21 = base, X19 = start
        vector, scalar, clone, short, early_return = 0x16c, 8, 0x164, 0x168, 0x3c
    else:
        r.fixed(0,prologue + [0xaa0203f4,0xaa0103f3,0xa9405817,0xeb01005f,0x54000183,0xeb16029f,
                0x54000148,0xeb130282,0x54000961,0x52800020,*epilogue])
        r.fixed(0x164,[0x8b1302e1])  # X23 = base, X19 = start
        vector, scalar, clone, short, early_return = 0, 0, 0, 0, 0x40
    blocks = [(0x74,0xc4,0x168,vector,clone),(0xd4,0x160,0x1b8,vector,clone),
              (0x18c,0x1f0,0x270,vector,clone),(0x360,0x40c,0x308,scalar,short)]
    pairs = [(p+delta,off+p-lo+dst) for lo,hi,off,delta,dst in blocks for p in range(lo,hi,4)]
    corr = dict(pairs)
    corr.update({0xc4+vector:0x3d0+short,0x40c+scalar:early_return,0x418+scalar:0x3b4+short})
    for p,q in pairs:
        clone_instruction(ref,p,r,q,corr)
    # The zeroed vector is FP-64 = SP+80. X1/X2 still name the remaining
    # input and 0..15 count. The five caller-saved Q registers occupy
    # SP+0..79. Reload their original values around the actual memcpy call.
    v=ShiftedRoutine(r,clone)
    v.fixed(0x244,[0x3c9c03a0,0xb4000142,0xd10103a0,0xad01c3f1,0xad00cbf3,0x3d8003f4])
    w=v.get(0x25c)
    require(w>>26==0b100101 and imports.get(v.base+0x25c+4*signed(w&0x3ffffff,26))=="_memcpy",
            "wrong UTF-8 word tail call")
    v.fixed(0x260,[0xad404ff4,0xad4147f2,0x3dc013f0,0x3cdc03a0])
    v.fixed(0x2d4,epilogue)
    r.fixed(0x3b4+short,[0x52800000,*epilogue,0x52800020,*epilogue])
    require(r.seen == set(range(0,early_return+24,4))|set(range(0x164+clone,0x2ec+clone,4))|set(range(0x308+short,0x3ec+short,4)),
            "uncovered UTF-8 word scan instruction")
    return len(r.seen)


def run(image,core,*,release=False):
    # Bind the reviewed span guards, walking and word packing to the exact
    # Core whose contracts are proved by the signed package. The lane proof
    # separately derives eight lane predicates from the actual block body.
    part={"fns":[f for f in core["fns"] if
                 (f["name"]["module"]=="simdutf8" and f["name"]["name"] in
                  ("valid_utf8","utf8_words","utf8_block","equal_byte")) or
                 f["name"]=={"module":"payload","name":"valid_utf8"}],
          "spec_fns":[f for f in core["spec_fns"] if f["name"]["module"]=="simdutf8"]}
    require(binding_digest(core, part) == "f1a203863aa54549d0efca374396e734323c859c057431ff9ec8f1bb1ff3c7e9",
            "review the changed UTF-8 Core and contracts")
    ids={f["name"]["module"]:i for i,f in enumerate(core["fns"]) if f["name"]["name"]=="valid_utf8"}
    entries=image.core_entries(core)
    address,code=entries[ids["simdutf8"]]
    r=Routine(address,code)
    # 128 private stack bytes; callee FP/LR saved at SP+112. FP is SP+112;
    # copy [ptr,len] to FP-32. Unsigned end<start or end>len returns false.
    # On that edge the same two tests repeat over unchanged registers, so
    # both tests falling through (to +0x4c) is infeasible. Valid subtraction
    # either returns true for zero bytes or starts on data+start.
    vector, scalar = (0x16c, 8) if release else (0, 0)
    v, s = ShiftedRoutine(r,vector), ShiftedRoutine(r,scalar)
    r.fixed(0,[0xd10203ff,0xa9077bfd,0x9101c3fd,0x3dc00000,0x3c9e03a0,
               0xf85e83a8,0xeb01005f,0x540000e3,0xeb08005f,0x540000a8,
               0xeb010042,0x54000d61 if release else 0x54000201,0x52800020,
               0x140000f8 if release else 0x140000f6,0x52800000,0xeb01005f,
               0x54001ea3 if release else 0x54001e63,0xeb08005f,0x54001e68 if release else 0x54001e28])
    v.fixed(0x6c,[0xf85e03a8,0x8b010101,0xf101005f,0x540001a3])
    # Test n>=16, empty short remainder, or enter scalar with W0=X8=1.
    v.fixed(0xac,[0xf100405f,0x54000122,0xb4000082,0x52800028,0x52800020,
                 0x14000051 if release else 0x140000aa,0x52800020,0xa9477bfd,0x910203ff,0xd65f03c0])
    imports, _ = linkage(image)
    check_vector(v,image,imports)
    check_scalar(s)
    # Success and failure paths restore caller FP, LR, and the original SP.
    s.fixed(0x40c,[0xa9477bfd,0x910203ff,0xd65f03c0,0x52800000,0xa9477bfd,0x910203ff,0xd65f03c0])
    require(r.seen==set(range(0,0x4c,4))|set(range(0x6c+vector,0x1fc+vector,4))|set(range(0x360+scalar,0x428+scalar,4)),
            "UTF-8 success, rejection or short-input instruction unaccounted")
    # Norito's payload::valid_utf8 copies the descriptor to a 32-byte frame,
    # preserves start and end in X1,X2, calls the proven routine, and returns.
    addr,code=entries[ids["payload"]]
    wrapper=Routine(addr,code)
    wrapper.fixed(0,[0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x910003e0])
    bl=wrapper.get(24)
    require(bl>>26==0b100101 and addr+24+4*signed(bl&0x3ffffff,26)==address, "bad UTF-8 wrapper callee")
    wrapper.fixed(28,[0xa9417bfd,0x910083ff,0xd65f03c0])
    require(len(code)==40,"unexpected wrapper size")
    return {"simdutf8::valid_utf8":len(r.seen),"payload::valid_utf8":len(wrapper.seen),
            "simdutf8::utf8_words":check_words(image,core,entries,r,imports,release)}


PUBLIC = "simdutf8::valid_utf8"
PRIVATE = "simdutf8::utf8_words"
RELEASE = Path(__file__).resolve().parent / "release"


def counterexample(base, raw):
    # One instruction mutation to B.NE . in the inner continuation loop. A
    # valid three-byte sequence leaves X12=1 and Z clear at the first backedge.
    relative = 0x40c
    raw = bytearray(raw)
    original = struct.unpack_from("<I", raw, relative)[0]
    require(original == 0x54ffff81, "unexpected continuation branch")
    replacement = original & ~(0x7ffff << 5)
    struct.pack_into("<I", raw, relative, replacement)
    routine = ShiftedRoutine(Routine(base, bytes(raw)), 8)
    data = bytes([0xe1, 0x80, 0x80])
    state = Scalar(routine, {1: Offset("input"), 2: len(data)}, data)
    pc = 0x370 - 8
    for cost in range(60):
        if pc + 8 == relative:
            break
        pc = state.step(pc)
    require(pc + 8 == relative and state.x[12] == 1 and state.flags[1] is False,
            "missing concrete loop witness")
    before = state.x.copy(), state.flags
    require(state.step(pc) == pc and (state.x, state.flags) == before, "mutant can escape")
    return dict(pc=base + relative, original=original, replacement=replacement, bytes=data.hex(),
                prefix_instructions=cost, remaining=state.x[2], need=state.x[9], left=state.x[12])


def check_high_bit(image, base, data, start, stop, *, private):
    state = Simd(Routine(base, data), image)
    state.data = [255] * 64
    state.x[1] = 0
    state.run(start, stop)
    if private:
        require(state.reads == [(0, 32), (32, 32)], "unexpected high-bit witness loads")
    require(state.x[8] == ("le32", (("max", (255,) * 16), 0, 0, 0)),
            "concrete 64-byte input does not set the TBNZ condition")


def observe_text(image, core, out, entries):
    """Observe the linked calls with the separate Core, copy and SIMD interpreters."""
    from core_binding import encoded, run_checker
    from macho import annotate, words
    from native_suite import copy_proof, text_object

    imports, probes = linkage(image)
    routines = []
    for name in ("text::empty", "text::assign", "text::copy", PUBLIC, PRIVATE,
                 "simdutf8::utf8_block", "payload::valid_utf8"):
        base, body = entries[name]
        code = words(body)
        depths = []
        if name in (PUBLIC, PRIVATE):
            depths, _ = annotate(base, code, set(image.starts), imports, probes)
        routines.append([base, code, depths])
    observed = dict(routines=routines, starts=list(image.starts),
                    imports=list(imports.items()), probes=sorted(probes))
    models = [RELEASE / "text_imports.lean.inc"]
    models.extend(RELEASE / "text_calls" / (key + ".lean.inc")
                  for key in ("constructor", "dispatch", "setup", "changed", "tail", "roots", "marshal"))
    raw = run_checker("release/text_calls", [], [encoded(observed)], trailing=models)
    header, source = raw.split(b"\n", 1)
    copies = out / "copy"
    copies.mkdir(exist_ok=True)
    copy_result = copy_proof(image, core, copies)
    obj = text_object(image, core, out / "object", release=True)
    semantics = {**obj, **run(image, core, release=True), "text::copy": copy_result}
    return encoded([source.decode(), json.loads(header)]), semantics


def observed_progress(phase, image, core, out, public, vector, scalar):
    from core_binding import encoded, run_checker
    from macho import words

    def proof(label, data, *models):
        files = [RELEASE / (name + ".lean.inc") for name in (*models, "utf8_bounds/" + label)]
        return run_checker("release/utf8_bounds", [label], [encoded(data)], trailing=files)

    def report(folder, name):
        return json.loads((folder / name).read_bytes())

    names = ["::".join(f["name"][k] for k in ("module", "name")) for f in core["fns"]]
    entries = {names[i]: routine for i, routine in image.core_entries(core).items()}
    require(len(set(names)) == len(names), "ambiguous release entry")
    base, body = entries[PUBLIC]
    facts = dict(phase=phase)
    parts = []
    if phase == "imports":
        packet, facts["semantics"] = observe_text(image, core, out, entries)
        parts.append(encoded(core))
    elif phase == "scalar":
        routine = Routine(base, body)
        shifted = ShiftedRoutine(routine, 8)
        check_scalar(shifted)
        shifted.fixed(0x40c, [0xa9477bfd, 0x910203ff, 0xd65f03c0, 0x52800000,
                              0xa9477bfd, 0x910203ff, 0xd65f03c0])
        routine.fixed(0x220, [0xb4000082, 0x52800028, 0x52800020, 0x14000051, 0x52800020,
                              0xa9477bfd, 0x910203ff, 0xd65f03c0])
        packet = proof(phase, dict(base=base, code=words(body[0x220:0x430]),
                                   mutation=counterexample(base, body)))
        parts.append((RELEASE / "utf8_progress_scalar.lean.inc").read_bytes())
    else:
        memcpy, = [p for p, symbol in linkage(image)[0].items() if symbol == "_memcpy"]
        observed = dict(base=base, code=words(body), memcpy=memcpy)
        if phase == "complete":
            wrap, payload = entries["payload::valid_utf8"]
            check_high_bit(image, base, body, 0x1e8, 0x204, private=False)
            facts.update(vector=report(vector, "utf8-progress.json"), scalar=report(scalar, "utf8-scalar-progress.json"))
            packet = proof(phase, dict(observed, wrapper=wrap, payload=words(payload), **facts),
                           "utf8_progress_complete")
        else:
            facts["semantics"] = run(image, core, release=True)
            packet = proof("vector", observed, "text_imports", "utf8_progress")
            if phase == "vector":
                parts.append((RELEASE.parent / "Flow.lean").read_bytes())
            else:
                facts.update(reference=base, public=report(public, "utf8-complete.json"))
                start, raw = entries[PRIVATE]
                parts.extend([(RELEASE / "utf8_words.lean.inc").read_bytes(), raw,
                              (vector / "Utf8Progress.lean").read_bytes(), (scalar / "Utf8ScalarModel.lean").read_bytes(),
                              (RELEASE / "utf8_progress_scalar.lean.inc").read_bytes(), json.loads(packet)[0].encode()])
                code = words(raw)
                packet = proof(phase, dict(base=start, code=code, memcpy=memcpy))
                load, = [i for i, w in enumerate(code) if w == 0xad400420]
                stop = json.loads(packet)[-1]["mutation"]["pc"] - start
                check_high_bit(image, start, raw, load * 4, stop, private=True)
    return json.loads(run_checker("release/utf8_bounds", ["archive"], [encoded(facts), packet, image.data, *parts]))


def release_proof(image, core, out, *, mode="complete", utf8=None, vector=None, scalar=None, checked_inputs=False):
    """Compile the native plan in dependency order and publish only after rechecking each module."""
    from norito import write_json
    from release.acyclic_progress import compile_module
    from release.failure_flow import compile_guard_module

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    public = Path(utf8).resolve() if utf8 else out
    vector, scalar = (vector or public / "vector").resolve(), (scalar or public / "scalar").resolve()
    if mode == "complete":
        release_proof(image, core, vector, mode="vector")
        release_proof(image, core, scalar, mode="scalar")
    plan = observed_progress(mode, image, core, out, public, vector, scalar)
    if mode == "imports":
        compile_guard_module(RELEASE.parent / "Flow.lean", out)
    def compile_unit(unit):
        name, source = unit
        if mode in ("complete", "words"):
            compile_module(out, name, source, [out, vector, scalar])
        else:
            path = out / (name + ".lean")
            if mode == "scalar" and checked_inputs and name != "Utf8ScalarProgress":
                require(path.read_bytes() == source.encode() and path.with_suffix(".olean").is_file(),
                        f"missing or stale checked scalar input: {path.name}")
            else:
                path.write_text(source)
                compile_guard_module(path, out)

    if mode in ("scalar", "words"):
        # The rows share only the model and code. Join after every row has replayed.
        from concurrent.futures import ThreadPoolExecutor
        model, data, *rows, endpoint = plan["modules"]
        compile_unit(model)
        compile_unit(data)
        with ThreadPoolExecutor(max_workers=4 if mode == "scalar" else 2) as pool:
            list(pool.map(compile_unit, rows))
        compile_unit(endpoint)
    else:
        for unit in plan["modules"]:
            compile_unit(unit)
    if mode == "complete":
        (out / "Utf8Complete-axioms.log").replace(out / "axiom-audit.log")
    write_json(out / plan["filename"], plan["report"])
    return plan["report"]


def progress_cli(args):
    p = argparse.ArgumentParser(prog="utf8_progress.sh", description="Replay linked Text and UTF-8 progress certificates.")
    p.add_argument("--mode", choices=("vector", "scalar", "complete", "words", "imports"), default="vector")
    for key in ("image", "core", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    for key in ("utf8", "vector", "scalar"):
        p.add_argument("--" + key, type=Path)
    a = p.parse_args(args)
    if a.mode == "words" and not a.utf8:
        p.error("--mode words requires --utf8")
    if a.mode != "words" and any((a.utf8, a.vector, a.scalar)):
        p.error("--utf8, --vector and --scalar apply only to --mode words")
    report = release_proof(Image(a.image), json.loads(a.core.read_bytes()), a.out, mode=a.mode,
                           utf8=a.utf8, vector=a.vector, scalar=a.scalar)
    if a.mode == "imports":
        print(f'Checked {len(report["memory_sites"])} memory and {len(report["internal_sites"])} internal transfer sites')
    elif a.mode == "words":
        keys = ("image_sha256", "name", "start", "machine_sha256", "words", "reachable_semantics_words",
                "scalar_states", "vector_rows", "scalar_maximum", "linear_bound", "domain", "mutation", "proof_sha256")
        print({key: report[key] for key in keys})
    elif a.mode == "complete":
        print(report["main_instruction_bound"])
    elif a.mode == "scalar":
        print(f"Checked {report['checked_states']} states with at most {report['scalar_linear']['maximum']} nonempty-tail instructions")
    else:
        print(report["checked_control_points"], "UTF control points")


def path_checker(mode, *inputs, models=()):
    from core_binding import run_checker
    return run_checker("release/utf8_paths", [mode], inputs, trailing=models)


def observe_block(core):
    """Run the independent Core interpreter before introducing lane predicates."""
    from core_binding import encoded
    from core_expr import Terms
    from core_source import Core, inputs

    fid, = [i for i, fn in enumerate(core["fns"])
            if fn["name"] == {"module": "simdutf8", "name": "utf8_block"}]
    terms = Terms()
    args, regs, domain = inputs(core, core["fns"][fid], terms)
    source = Core(core, terms)
    returns, result = terms.outcomes(source.run(fid, args, domain), 1)
    return encoded(dict(current=regs[0].name, previous=regs[1].name, binders=terms.binders(),
                        lines=[[term.name, term.width, rhs] for term, rhs in terms.lines],
                        returns=returns.name, unfinished=source.unfinished.name, result=result.name))


def source_utf8(core, directory):
    """Check both Lean modules and independently replay the reflected LRAT."""
    import os
    import subprocess
    from core_binding import replay
    from macho import PIN

    directory = directory.resolve()
    name = "Utf8SourceBlock"
    source = directory / (name + ".lean")
    source.write_bytes(path_checker("lanes", observe_block(core), models=[RELEASE.parent/"core_axioms.lean.inc"]))
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=PIN, text=True).strip())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), str(PIN/".lake/build/lib/lean")]),
               MAKOTO_CORE_LRAT_DIR=str(directory), MAKOTO_CORE_CADICAL=str(prefix/"bin/cadical"))
    subprocess.run(["lake", "build", "--wfail", "Makoto.Utf8Pairs"], cwd=PIN, check=True)
    path = directory/"audit/Norito/Utf8Machine.olean"
    path.parent.mkdir(parents=True, exist_ok=True)

    def lean(*args):
        subprocess.run(["lake", "env", *args], cwd=PIN, env=env, check=True)

    lean("lean", "-DwarningAsError=true", "-o", path, "audit/Norito/Utf8Machine.lean")
    lean("leanchecker", "audit.Norito.Utf8Machine")
    lean("lean", f"-Dsat.solver={RELEASE.parent/'core_lrat.sh'}", "-DwarningAsError=true",
         "-R", directory, "-o", directory/(name+".olean"), source)
    lean("leanchecker", name)
    replay(directory/"problem.cnf", directory/"refutation.lrat")
    print("Lean and independent LRAT replay verified the Core SWAR block for all input word pairs "
          "whose preceding byte is at most F4, including all reachable accepted prefixes.")


def source_cli(argv):
    import tempfile
    parser = argparse.ArgumentParser(prog="utf8_core.sh", description="Check all eight UTF-8 lanes of a Core word.")
    parser.add_argument("core", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    core = json.loads(args.core.read_bytes())
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        source_utf8(core, args.output)
    else:
        with tempfile.TemporaryDirectory(prefix="utf8-core-") as stage:
            source_utf8(core, Path(stage))


def evidence(mode, facts, image, core, *parts):
    from core_binding import encoded
    payloads = [part.read_bytes() if isinstance(part, Path) else part for part in parts]
    return json.loads(path_checker("receipt", encoded(dict(facts, mode=mode)), image.data, core, *payloads))


def validator_modules(image, core):
    """Collect raw registers at cutpoints using the independent ARM64 evaluator."""
    fid = next(i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'simdutf8', 'name': 'valid_utf8'})
    entry, code = image.core_entries(core)[fid]
    vectors = Simd(ShiftedRoutine(Routine(entry, code), 0x16c), image)
    vectors.run(0xd4, 0x104)
    data = bytearray()
    for reg in (18, 19, 17):
        data.extend(vectors.v[reg])
    routine = ShiftedRoutine(Routine(entry, code), 8)
    pointer = Offset('input')
    for start, stops, ptr, initial, outputs in json.loads(path_checker('samples')):
        registers = {ptr: pointer, **dict(initial)}
        for b in range(256):
            state = Scalar(routine, registers, bytes([b]))
            pc = state.run(start, set(stops))
            data.extend(struct.pack('<H', pc))
            # 255 marks an unset or out-of-range register. Only registers
            # live on this return path are consumed by the Makoto checker.
            for reg in outputs:
                value = state.x.get(reg)
                if reg == ptr:
                    data.append(int(value == add(pointer, 1)))
                else:
                    data.append(value if type(value) is int and 0 <= value < 255 else 255)
    return json.loads(path_checker('modules', data, models=[RELEASE]))


def public_contracts(core):
    from core_binding import encoded
    functions = [{k: fn[k] for k in ('name', 'ret', 'public', 'ensures')}
                 for fn in core['fns'] if fn['name']['name'] == 'valid_utf8'
                 and fn['name']['module'] in ('payload', 'simdutf8')]
    doc = dict(functions=functions, specs=[fn['name'] for fn in core['spec_fns']])
    return json.loads(path_checker('validators', encoded(doc)))


def replay_definition(directory, source, name, paths, *args):
    import os
    import subprocess
    from macho import PIN

    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    subprocess.run(["lean", *args, "-DwarningAsError=true", "-R", directory,
                    "-o", source.with_suffix(".olean"), source], cwd=PIN, env=env, check=True)
    subprocess.run(["leanchecker", name], env=env, cwd=PIN, check=True)


def verify_blocks(inputs, out):
    """Replay the signed packed predicate and its independent lane proof."""
    from core_binding import verify_frame
    from macho import PIN
    from norito import bind_source, write_json
    from release.acyclic_progress import compile_module

    inputs, out = inputs.resolve(), out.resolve()
    image = Image(inputs / "image")
    core = (inputs / "core").read_bytes()
    ofuda = (inputs / "ofuda").read_bytes()
    signed = bind_source(image, core, (inputs / "artifact").read_bytes(), ofuda, (inputs / "source-replay.jsonl").read_bytes())
    spec = (inputs / "definitions").read_bytes()
    changed = path_checker("block", spec, ofuda).decode()
    part = out / "words"
    words = (RELEASE / "utf8_block_source_words.lean.inc").read_text()
    verify_frame(part, "Utf8BlockWords", "Norito.Release.Utf8BlockSource.packedLanes", words, namespace_audit=True)
    paths = [out, part, PIN / ".lake/build/lib/lean"]
    defs = out / "MakotoPkg/Defs.lean"
    defs.parent.mkdir(parents=True, exist_ok=True)
    defs.write_bytes(spec)
    replay_definition(out, defs, "MakotoPkg.Defs", paths, "-DautoImplicit=false", "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096")
    compile_module(out, "Utf8BlockSource", (RELEASE / "utf8_block_source.lean.inc").read_text(), paths)
    compile_module(out, "Utf8BlockControls", changed, paths)
    report = evidence("block", dict(signed=signed), image, core, spec, part / "Utf8BlockWords.lean",
                      part / "problem.cnf", part / "refutation.lrat", out / "Utf8BlockSource.lean", out / "Utf8BlockControls.lean")
    write_json(out / "utf8-block-source.json", report)
    return report


def result_sources():
    checker = RELEASE / "utf8_paths"
    return [checker / "Kamotsu.toml", *sorted((checker / "src").glob("*.mkt"))]


def public_result(inputs, stage):
    import subprocess
    from core_binding import module_identity_sources, objects, stale_archive_control
    from macho import PIN
    from norito import bind_source, sha
    from release.acyclic_progress import compile_module
    from release.controls.replay import check_words as reject_edits
    from release.header_writer import sat_module

    files = [Path(__file__), RELEASE / "utf8_result.sh", RELEASE / "utf8_block_source.sh",
             RELEASE.parent / "core_axioms.lean.inc", RELEASE.parent / "core_binding.py",
             PIN / "audit/Norito/Utf8Machine.lean"]
    files.extend(RELEASE / "controls" / path for path in ("replay.py", "word_cases.json", "src/main.mkt", "Kamotsu.toml", "cases.json"))
    files.extend(RELEASE / ("utf8_" + name + ".lean.inc") for name in
                 ("block_source", "block_source_words", "result", "pack", "fullword", "scan_bytes", "scan",
                  "walk_source", "vector_result", "dispatch", "complete"))
    native_files = [*result_sources(), *module_identity_sources()]
    proof_source = {path: sha(path.read_bytes()) for path in [*files, *native_files]}
    original = {name: (inputs / name).read_bytes() for name in
                ("core", "artifact", "ofuda", "definitions", "image", "source-replay.jsonl")}
    snapshot = stage / "inputs"
    snapshot.mkdir()
    for name, data in original.items():
        (snapshot / name).write_bytes(data)
    image = Image(snapshot / "image")
    core = json.loads(original["core"])
    binding = bind_source(image, original["core"], original["artifact"], original["ofuda"], original["source-replay.jsonl"])
    entries = run(image, core, release=True)
    public = public_contracts(core)
    lib = PIN / ".lake/build/lib/lean"
    block = stage / "block"
    machine = block / "audit/Norito/Utf8Machine.lean"
    machine.parent.mkdir(parents=True)
    machine.write_bytes((PIN / "audit/Norito/Utf8Machine.lean").read_bytes())
    subprocess.run(["lake", "build", "--wfail", "Makoto.Utf8Pairs", "Makoto.Prelude", "Makoto.Proof.Termination"], cwd=PIN, check=True)
    replay_definition(block, machine, "audit.Norito.Utf8Machine", [block, lib], "-j1")
    block_report = verify_blocks(snapshot, block)
    full = stage / "full-word"
    paths = [stage, full, block, block / "words", lib]
    modules = {"MakotoPkg.Defs": sha(original["definitions"]), "audit.Norito.Utf8Machine": sha(machine.read_bytes())}
    for name, source in validator_modules(image, core):
        if name == "Utf8FullWord":
            full_report = sat_module(full, name, source, paths)
            modules[name] = full_report["source"]
        else:
            modules[name] = compile_module(stage, name, source, paths)
    rejected = reject_edits("utf8", image, core, release=True)
    compiled = objects(stage, paths)
    stale = stale_archive_control(stage, paths)
    require(all((inputs / name).read_bytes() == data == (snapshot / name).read_bytes() for name, data in original.items()),
            "proof inputs changed")
    require(all(sha(path.read_bytes()) == fingerprint for path, fingerprint in proof_source.items()),
            "proof source changed during verification")
    facts = dict(compiled_modules=compiled, stale_module_control=stale, signed=binding, block=block_report,
                 checked_entries=entries, modules=modules, native_mutations_rejected=rejected,
                 eight_byte_assembly=full_report, validator_axioms=(stage / "Utf8Complete-axioms.log").read_text().strip(),
                 public_entries=list(public), proof_directory=stage.name,
                 code_sha256={str(path.relative_to(RELEASE)) if path in native_files else path.name: checksum
                              for path, checksum in proof_source.items()})
    return evidence("public", facts, image, original["core"], original["definitions"], original["ofuda"])


def dependent_result(mode, public_file, stage):
    """Check either consumer against the exact archived proof selected by its receipt."""
    from core_binding import check_archive, encoded, objects, stale_archive_control
    from macho import PIN
    from norito import bind_source, sha, signed_clauses
    from release.acyclic_progress import compile_module
    from release.normal_effects import proof_directory

    report = public_file.read_bytes()
    public = json.loads(report)
    archive = proof_directory(public_file, public)
    require(json.loads((archive / "utf8-result.json").read_bytes()) == public, "changed public UTF-8 receipt")
    paths = [stage, archive, archive / "full-word", archive / "block", archive / "block/words", PIN / ".lake/build/lib/lean"]
    inputs = archive / "inputs"
    image = Image(inputs / "image")
    raw = (inputs / "core").read_bytes()
    core = json.loads(raw)
    fids = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)
    validator = fids["simdutf8", "valid_utf8"]
    imports, _ = linkage(image)
    if mode == "words":
        model = RELEASE / "utf8_words_result.lean.inc"
        files = [Path(__file__), RELEASE / "utf8_result.sh", model, *result_sources()]
        fingerprints = {path: sha(path.read_bytes()) for path in files}
        fid = fids["simdutf8", "utf8_words"]
        fn = core["fns"][fid]
        addr, body = entries[fid]
        terms = dict(specs=[f["name"] for f in core["spec_fns"]], requires=fn["requires"], ensures=fn["ensures"])
        edits, controls = json.loads(path_checker("words", encoded(terms), body))
        reference = Routine(*entries[validator])
        covered = check_words(image, core, entries, reference, imports, True)
        for name, pc, word in controls:
            changed = path_checker("edit", body, encoded([pc, None, word]))
            try:
                check_words(image, core, entries | {fid: (addr, changed)}, reference, imports, True)
            except VerificationError:
                continue
            raise ValueError("accepted private UTF-8 mutation: " + name)
        compile_module(stage, "Utf8WordsResult", model.read_text(), paths)
        require(all(sha(path.read_bytes()) == expected for path, expected in fingerprints.items()),
                "private UTF-8 proof source changed during verification")
        facts = dict(public_proof_directory=str(archive), signed=public["signed"], entry_address=addr,
                     checked_instructions=covered, rejected_mutations=[label for label, _, _ in controls],
                     rejected_source_mutations=edits,
                     code_sha256={str(path.relative_to(RELEASE.parent)): h for path, h in fingerprints.items()})
        return evidence(mode, facts, image, raw, archive / "utf8-result.json", body, stage / "Utf8WordsResult.lean",
                        stage / "Utf8WordsResult.olean", Path(__file__))

    from native_suite import bind_text, text_assignment
    signed = bind_source(image, raw, (inputs / "artifact").read_bytes(), (inputs / "ofuda").read_bytes(),
                         (inputs / "source-replay.jsonl").read_bytes())
    bind_text(core)
    fid = fids["text", "assign"]
    start, code = entries[fid]
    callee = entries[validator][0]
    assignment = text_assignment(Routine(start, code), callee, imports=imports)
    words, observed = assignment["count"], assignment["observed"]
    post = signed_clauses(core, "assign", fid)
    doc = dict(observed, words=words, signed=post, altered=signed_clauses(core, "assign-control", fid))
    source, control, edits = json.loads(path_checker("assign", encoded(doc), code,
        (RELEASE / "text_assign_result.lean.inc").read_bytes(), (RELEASE / "text_assign_control.lean.inc").read_bytes()))
    controls = []
    for offset, original, new in edits:
        changed = path_checker("edit", code, encoded([offset, original, new]))
        try:
            text_assignment(Routine(start, changed), callee, imports=imports)
        except ValueError as exc:
            controls.append(dict(pc=start+offset, original=original, replacement=new, reason=str(exc)))
        else:
            raise ValueError(f"accepted changed assignment at {offset:#x}")
    check_archive(public, archive, paths)
    compile_module(stage, "SpanHeap", (RELEASE / "span_heap.lean.inc").read_text(), paths)
    compile_module(stage, "TextAssignResult", source, paths)
    compile_module(stage, "TextAssignControl", control, paths)
    check_archive(public, archive, paths)
    facts = dict(signed=signed, start=start, validator=callee, reachable_words=words, observed=observed,
                 native_controls=controls, proof_directory=stage.name, compiled_modules=objects(stage, paths),
                 stale_module_control=stale_archive_control(stage, paths))
    return evidence(mode, facts, image, raw, report, code, post.encode(), stage / "TextAssignResult.lean",
                    stage / "TextAssignControl.lean", stage / "SpanHeap.lean")


def result_cli(argv):
    import tempfile
    from norito import write_json

    parser = argparse.ArgumentParser(prog="utf8_result.sh", description="Replay signed UTF-8 and Text assignment proofs.")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--block", action="store_true", help="check the packed UTF-8 source predicate and mask edits")
    modes.add_argument("--assign", action="store_true", help="check the public Text assignment using utf8-result.json")
    modes.add_argument("--words", action="store_true", help="check the private scanner against a public proof directory")
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args(argv)
    args.out.mkdir(parents=True, exist_ok=True)
    if args.block:
        print(verify_blocks(args.inputs, args.out)["theorem"])
        return
    stage = Path(tempfile.mkdtemp(dir=args.out.resolve(), prefix="proofs-"))
    if args.assign:
        receipt = dependent_result("assign", args.inputs, stage)
        filename = "text-assign-result.json"
    elif args.words:
        receipt = dependent_result("words", args.inputs / "utf8-result.json", stage)
        filename = "utf8-words-result.json"
    else:
        receipt = public_result(args.inputs.resolve(), stage)
        filename = "utf8-result.json"
    write_json(stage / filename, receipt)
    write_json(args.out / filename, receipt | {"proof_directory": stage.name})
    if args.assign:
        print(receipt["theorem"], receipt["reachable_words"], len(receipt["native_controls"]))


if __name__=="__main__":
    if sys.argv[1:2] == ["--core"]:
        source_cli(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1:2] == ["--result"]:
        result_cli(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1:2] == ["--progress"]:
        progress_cli(sys.argv[2:])
        sys.exit(0)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact",type=Path)
    parser.add_argument("core",type=Path)
    parser.add_argument("--release", action="store_true")
    args=parser.parse_args()
    print(run(Image(args.artifact),json.loads(args.core.read_bytes()), release=args.release))
