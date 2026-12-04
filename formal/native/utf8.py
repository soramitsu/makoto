"""Check the ARM64 Norito UTF-8 decoder on the linked library image.

The vector block interpreter uses independent symbolic byte lanes. Finite
scalar classifications are checked exhaustively at each control cutpoint.
"""
import argparse
from core_binding import binding_digest
import json
from pathlib import Path
import struct

from crc16 import Offset, add, logic_mask, signed, require, VerificationError
from flow import linkage
from macho import Image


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
    # Core whose contracts are proved by the signed package. utf8_core.py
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


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact",type=Path)
    parser.add_argument("core",type=Path)
    args=parser.parse_args()
    print(run(Image(args.artifact),json.loads(args.core.read_bytes())))
