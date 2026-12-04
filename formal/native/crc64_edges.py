"""Execute CRC64 entry, partial-word alignment, scalar tails and return from linked A64 words.

Source bytes and the running CRC are independent affine GF(2) forms. Integer
control values are exact unsigned words. A Long represents every representable
length at least 16 with a given residue, through the vector initializer.
"""
from dataclasses import dataclass
import struct

from crc16 import Offset, inputs, literal, logic_mask, pmull, require, signed, xor, zext

MASK = (1 << 64) - 1
POLY = 0xc96c5795d7870f42
SAVE = (0x6dbe2beb, 0x6d0123e9)
RESTORE = (0x6d4123e9, 0x6cc22beb)


def crc(state, data):
    for start in range(0, len(data), 8):
        state = xor(state, zext(data[start:start+8], 64))
        for _ in range(8):
            state = xor(state[1:] + (0,), tuple(state[0] if POLY >> i & 1 else 0 for i in range(64)))
    return state


@dataclass(frozen=True)
class Long:
    residue: int
    delta: int = 0


def add(x, n):
    if isinstance(x, Offset):
        return Offset(x.name, x.delta + n)
    if isinstance(x, Long):
        require(16+x.residue+x.delta+n >= 0 and ((MASK-x.residue)//16)*16+x.residue+x.delta+n <= MASK,
                "length arithmetic may wrap")
        return Long(x.residue, x.delta+n)
    require(isinstance(x, int), "noninteger address or counter arithmetic")
    return (x+n) & MASK


def shift(bits, n, right):
    if not n:
        return bits
    zeros = (0,)*n
    return bits[n:] + zeros if right else zeros + bits[:-n]


def equal(a, b):
    if isinstance(a, Offset) and b == 0:
        return False  # source and supplied destination are valid non-null pointers
    if isinstance(a, Long):
        require(16+a.residue+a.delta > b, "ambiguous equality over lengths")
        return False
    require(isinstance(a, int) and isinstance(b, int), "comparison of unconstrained register")
    return a == b


class Table:
    def __init__(self, image):
        self.addr = image.address("_mk_crc64_byte")
        data = image.read(self.addr, 2048)
        words = struct.unpack("<256Q", data)
        columns = [words[1 << i] for i in range(8)]
        for i, word in enumerate(words):
            value = 0
            for j, col in enumerate(columns):
                if i >> j & 1:
                    value ^= col
            require(value == word, "CRC64 table is nonlinear")
        self.columns = columns

    def load(self, base, idx):
        require(base == self.addr and not any(idx[8:]), "CRC64 table index/address mismatch")
        out = [0]*64
        for j, form in enumerate(idx[:8]):
            for bit in range(64):
                if self.columns[j] >> bit & 1:
                    out[bit] ^= form
        return tuple(out)


class CPU:
    def __init__(self, image, table, address, words, seed, data, size, copy, update):
        self.image, self.table, self.base, self.words = image, table, address, words
        self.data = data
        dest = Offset("dst") if copy else 0
        self.x = {0:seed if update else dest, 1:Offset("src"), 2:size, 31:0}
        if update:
            self.x[3] = dest
        self.v = {}
        self.writes = {}
        self.flags = None
        self.pc = 0
        self.seen = set()
        self.stack = 0

    def condition(self, c):
        a,b = self.flags
        if c in (0,1):
            return equal(a,b) == (c == 0)
        if isinstance(a, Long):
            require(16+a.residue+a.delta > b, "ambiguous unsigned branch")
            a = 16+a.residue+a.delta
        require(isinstance(a, int) and isinstance(b, int), "noninteger comparison")
        require(c in (2,3,8,9), "unknown condition")
        return {2:a>=b,3:a<b,8:a>b,9:a<=b}[c]

    def access(self, addr, size, rd, load, vector=False):
        if load and isinstance(addr, int) and vector:
            value = int.from_bytes(self.image.read(addr, size), "little")
            self.v[rd] = zext(value,128)
            return
        require(isinstance(addr,Offset) and addr.name == ("src" if load else "dst"), "unexpected memory base")
        bit = 8*addr.delta
        require(0 <= bit and bit+8*size <= len(self.data), "access outside valid span")
        if load:
            value = self.data[bit:bit+8*size]
            if vector:
                self.v[rd] = zext(value,128)
            else:
                self.x[rd] = zext(value,64)
        else:
            bits = self.v[rd] if vector else zext(self.x[rd],64)
            for i in range(size):
                self.writes[addr.delta+i] = bits[8*i:8*i+8]

    def step(self):
        pc = self.pc
        require(isinstance(pc,int) and 0<=pc<len(self.words), "branch outside function")
        op = self.words[pc]
        self.seen.add(pc)
        self.pc += 1
        rd, rn, rm = op&31, (op>>5)&31, (op>>16)&31
        imm, width = (op>>10)&4095, 64 if op>>31 else 32
        high, alu = op&0xffc00000, op&0xffe0fc00
        single = op&0xfffffc00
        x, v = self.x, self.v
        if op in SAVE+RESTORE:
            # Save/restore D11,D10,D9,D8 at SP-32 .. SP-1. All other
            # accepted instructions disallow SP writes and stack aliases.
            expected = (*SAVE,*RESTORE)
            require(self.stack < 4 and op == expected[self.stack], "invalid callee-save sequence")
            self.stack += 1
        elif op == 0xd65f03c0:
            require(self.stack == 4, "unbalanced return")
            self.pc = None
        elif op&0x7c000000 == 0x14000000:
            require(op>>31 == 0, "unexpected call")
            self.pc = pc+signed(op&0x3ffffff,26)
        elif op&0xff000010 == 0x54000000:
            if self.condition(op&15):
                self.pc = pc+signed((op>>5)&0x7ffff,19)
        elif op&0xff000000 == 0xb4000000:
            if equal(x[rd],0):
                self.pc = pc+signed((op>>5)&0x7ffff,19)
        elif op&0x9f000000 == 0x90000000:
            page = (self.base+4*pc)&~0xfff
            x[rd] = page + (signed(((op>>5)&0x7ffff)<<2 | (op>>29)&3,21)<<12)
        elif high in (0x91000000,0xd1000000,0xf1000000):
            if high==0xf1000000:
                self.flags = x[rn],imm
            require(rn!=31 and (rd!=31 or high==0xf1000000), "unexpected SP write")
            if rd!=31:
                x[rd] = add(x[rn], imm if high==0x91000000 else -imm)
        elif op&0xff200000 in (0x8b000000,0xcb000000,0xeb000000,0x4b000000):
            require((op>>22)&3==0, "unsupported shifted addition")
            left = x[rn]
            delta = x[rm] << ((op>>10)&63)
            if op&0xff000000 == 0xeb000000:
                self.flags = left, delta & MASK
            if rd!=31:
                value = add(left,delta if op>>24==0x8b else -delta)
                x[rd] = value & 0xffffffff if width==32 else value
        elif op&0x7f800000 in (0x12800000,0x52800000,0x72800000):
            k = 16*((op>>21)&3)
            value = ((op>>5)&0xffff)<<k
            kind = (op>>29)&3
            mask = (1<<width)-1
            if kind==0:
                value = mask ^ value
            if kind==3:
                value |= x[rd] & ~(0xffff<<k)
            x[rd] = value & mask
        elif op&0x7f800000 in (0x12000000,0x32000000,0x52000000):
            mask = logic_mask(op)
            value = x[rn]
            kind = (op>>29)&3
            if isinstance(value,Long):
                require(kind==0 and mask==15 and value.delta==0,"unproved length mask")
                x[rd]=value.residue
            elif isinstance(value,int):
                x[rd] = (value&mask,value|mask,value^mask)[kind] & ((1<<width)-1)
            else:
                bits = zext(value,width)
                if kind == 0:
                    out = tuple(bit if mask>>i&1 else 0 for i,bit in enumerate(bits))
                elif kind == 2:
                    out = xor(bits,zext(mask,width))
                else:
                    raise ValueError("unsupported ORR")
                x[rd] = zext(out,64)
        elif op&0x7fe0ffe0 == 0x2a2003e0:
            x[rd] = zext(xor(zext(x[rm],width), (1,)*width),64)
        elif op&0x7f200000 == 0x4a000000:
            mode,n = (op>>22)&3,(op>>10)&63
            require(mode in (0,1) and n < width, "invalid EOR shift")
            x[rd] = zext(xor(zext(x[rn],width),shift(zext(x[rm],width),n,mode==1)),64)
        elif alu == 0x9bc07c00:
            require(isinstance(x[rn],int) and isinstance(x[rm],int), "noninteger UMULH")
            x[rd] = (x[rn]*x[rm])>>64
        elif op&0xffe00c00 == 0x9a800400:
            x[rd] = x[rn] if self.condition((op>>12)&15) else add(x[rm],1)
        elif single in (0xd341fc00,0x531d7000):
            x[rd] = x[rn]>>1 if width==64 else (x[rn]<<3)&0xffffffff
        elif alu in (0x9ac02000,0x9ac02400):
            x[rd] = shift(zext(x[rn],64),x[rm]&63,alu==0x9ac02400)
        elif alu in (0xf8606800, 0xf8206800):
            # LDR/STR Xt with a byte offset in Xm, unscaled register addressing.
            require(isinstance(x[rm], int), "unknown register offset")
            self.access(add(x[rn], x[rm]), 8, rd, bool(op & (1 << 22)))
        elif op&0xffe0fc00 == 0xf8607800:
            idx = zext(x[rm],64)
            x[rd] = self.table.load(x[rn],idx)
        elif high in (0x39400000,0x39000000,0xf9400000,0xf9000000,0x3dc00000,0x3d800000):
            size = 16 if op>>24==0x3d else 8 if op>>24==0xf9 else 1
            self.access(add(x[rn],imm*size),size,rd,bool(op&(1<<22)), size==16)
        elif op&0xffe00c00 in (0x38400400,0x38000400,0xf8400400,0x38400000,0x38000000):
            off, post = signed((op>>12)&511,9), bool(op&(1<<10))
            size = 8 if op>>24==0xf8 else 1
            require(not post or rd!=rn,"writeback aliases transfer")
            addr=x[rn]
            self.access(addr if post else add(addr,off),size,rd,bool(op&(1<<22)))
            if post:
                x[rn]=add(addr,off)
        elif single==0x9e670000:
            v[rd]=zext(zext(x[rn],64),128)
        elif single in (0x9e660000,0x4e183c00):
            x[rd]=v[rn][0:64] if single==0x9e660000 else v[rn][64:128]
        elif single in (0x4e081c00,0x4e181c00):
            bits=zext(x[rn],64)
            v[rd] = bits+v[rd][64:] if single==0x4e081c00 else v[rd][:64]+bits
        elif op&~31==0x6f00e400:
            v[rd]=zext(0,128)
        elif alu==0x4ec03800:
            v[rd]=v[rn][:64]+v[rm][:64]
        elif single==0x4e080c00:
            v[rd]=zext(x[rn],64)*2
        elif alu==0x2e201c00:
            v[rd]=zext(xor(v[rn][:64],v[rm][:64]),128)
        elif alu==0x6e201c00:
            v[rd]=xor(v[rn],v[rm])
        elif alu==0x0ee0e000:
            v[rd]=pmull(v[rn][:64],v[rm][:64])
        else:
            raise ValueError(f"unsupported instruction {op:#010x} at {self.base+4*pc:#x}")
        # Scalar scratch may only clobber ordinary caller-saved registers.
        require(all(k<=17 or k==31 for k in x) and x[31]==0, "reserved integer register clobber")
        require(all(k<8 or k>15 for k in v), "entry or tail clobbers nonvolatile vector")

    def run(self, stops=()):
        for _ in range(1000):
            if self.pc is None or self.pc in stops:
                return
            self.step()
        raise ValueError("entry or tail failed to terminate")

    def copies(self, size, copy):
        require(self.writes == ({i:self.data[i*8:i*8+8] for i in range(size)} if copy else {}),
                "incorrect destination contents or extent")


def check(image, symbol, blocks, finishes, cpu_type=CPU):
    """Certify every entry path through a vector cutpoint or return, and the tails."""
    address, code = image.symbol(symbol)
    words = list(struct.unpack(f"<{len(code)//4}I",code))
    update = symbol == "_mk_crc64_update"
    require(update or symbol == "_mk_crc64_xz_copy", "unsupported CRC64 ABI")
    require(tuple(words[:2]) == SAVE, "unexpected stack frame")
    table = Table(image)
    starts = {b.copy:b.first for b in blocks}
    reductions = sorted(r.first+len(r.words) for r in finishes if r.kind=="barrett")
    require(len(reductions)==2,"expected two final cutpoints")
    tails = {b.copy: min(i for i in reductions if b.end<i) for b in blocks}
    require(tails[False]!=tails[True],"ambiguous reduction exits")
    seen = set()
    for copying in (False, True):
        for residue in range(16):
            seed = inputs(0,64) if update else zext(MASK,64)
            short = inputs(64,8*residue)
            cpu = cpu_type(image,table,address,words,seed,short,residue,copying,update)
            cpu.run()
            require(zext(cpu.x[0],64)==xor(crc(seed,short),zext(0 if update else MASK,64)),
                    "incorrect short-input CRC return")
            cpu.copies(residue,copying)
            seen.update(cpu.seen)
            # Defer every full group to the Lean-checked regions. The valid
            # domain of this initial cutpoint is n=16*q+residue for q>=1.
            data = inputs(64,128)
            cpu = cpu_type(image,table,address,words,seed,data,Long(residue),copying,update)
            cpu.run(starts.values())
            require(cpu.pc==starts[copying],"wrong vector dispatch")
            consumed = residue if residue>=8 else 16
            require(cpu.x[10]==Offset("src",consumed) and
                    (not copying or cpu.x[11]==Offset("dst",consumed)) and
                    cpu.x[13 if copying else 11]==Long(residue,-consumed),
                    "bad vector cutpoint pointer or remaining length")
            require(crc(zext(0,64),cpu.v[1]) == crc(seed,data[:consumed*8]),"incorrect partial-word seed")
            require(literal(cpu.v[0])==int("dabe95afc7875f40"*2,16) and
                    cpu.x[14 if copying else 13]==0xe05dd497ca393ae4 and
                    cpu.x[12]==0xdabe95afc7875f40 and cpu.x[8]==0x92d8af2baf0e1e85 and
                    cpu.x[9]==0x9c3e466c172963d5 and cpu.stack==2,
                    "missing reduction dependency at vector entry")
            cpu.copies(16,copying)
            seen.update(cpu.seen)
            # Independently quantify the running CRC, even in the complementing
            # library ABI. The vector proof supplies it in x0 or x8.
            running = inputs(0,64)
            cpu = cpu_type(image,table,address,words,running,short,residue,copying,update)
            cpu.x = {31:0, 10:Offset("src"), (13 if copying else 11):residue, (0 if update else 8):running}
            if copying:
                cpu.x[11] = Offset("dst")
            cpu.stack=2
            cpu.pc=tails[copying]
            cpu.run()
            require(zext(cpu.x[0],64)==xor(crc(running,short),zext(0 if update else MASK,64)),
                    "incorrect final CRC tail return")
            cpu.copies(residue,copying)
            seen.update(cpu.seen)
    return seen


def check_middle(words, blocks, ends, mini, bridges, update):
    """Compose live registers, counters and actual successors across all cutpoints."""
    for b in blocks:
        bridge = next((i,len(ws)) for copying,i,ws in bridges if b.copy==copying)
        merge4 = bridge[0]+bridge[1]
        require(b.end==bridge[0] and b.end-len(b.residual)+b.residual_skip==merge4,
                "eight-lane exit must reach the four-lane merge")
        parts = [m for m in mini if m.copy==b.copy]
        require([(m.count,m.absorb) for m in parts]==[(k,a) for k in (4,2,1) for a in (False,True)],
                "unexpected residual schedule")
        require(parts[0].first==merge4,"wrong four-lane predecessor")
        finish = next(r for r in ends if r.kind=="barrett" and r.first>=b.end)
        require(finish.words[-1]&31==(0 if update else 8),"wrong live return register")
        for i,m in enumerate(parts):
            following = parts[i+1].first if i+1<len(parts) else finish.first
            require(m.first+len(m.ops)+len(m.ctrl)==following,"disconnected adjacent machine groups")
            if not m.absorb:
                target = parts[i+2].first if i+2<len(parts) else finish.first
                require(m.first+len(m.ops)+m.next_guard==target,"skip must reach next merge")
        # Global frame for instructions whose local postcondition projects
        # only active lanes. The ARM procedure call standard preserves the low
        # halves of v8..v15; the decoded prologue supplies saves for v8..v11.
        # v0 and the four scalar constants must survive until their consumers.
        for op in words[b.first:finish.first]:
            rd = op&31
            top, single, alu = op&0xffc00000, op&0xfffffc00, op&0xffe0fc00
            vec = []
            gpr = []
            if alu in (0x0ee0e000,0x4ee0e000,0x6e201c00) or single in (0x9e670000,0x4e080c00):
                vec.append(rd)
            elif top in (0x3dc00000,0x3cc00000,0xad400000,0xacc00000):
                vec.append(rd)
                if top in (0xad400000,0xacc00000):
                    vec.append((op>>10)&31)
            elif (op&0xff800000 in (0xd2800000,0xf2800000) or
                  top in (0x91000000,0xd1000000,0xf1000000) or op&0xffe0ffe0==0xaa0003e0):
                if rd!=31:
                    gpr.append(rd)
            else:
                require(top in (0x3d800000,0x3c800000,0xad000000) or
                        op&0xff000010==0x54000000 or op&0xfc000000==0x14000000,
                        "unclassified live-register effect in checked region")
            require(not {0,12,13,14,15}.intersection(vec) and
                    not {8,9,12,14 if b.copy else 13}.intersection(gpr),
                    "clobber of nonvolatile register or later coefficient")


def mutation_checks(image,symbol,blocks,finishes):
    address,code = image.symbol(symbol)
    words = struct.unpack(f"<{len(code)//4}I",code)
    sites = [
        (next(i for i,w in enumerate(words) if w==SAVE[0]), 1),
        (next(i for i,w in enumerate(words) if w&0xfffffc00==0x39400000), 1<<10),
        (next(i for i,w in enumerate(words) if w&0xffe0fc00==0xf8607800), 1<<5),
        (next(i for i,w in enumerate(words) if w&0xffe0fc00==0x4ec03800), 1<<16),
        (next(i for i,w in enumerate(words) if w&0xfffffc00==0x531d7000), 1<<10),
        (next(i for i,w in enumerate(words) if w&0xffe0fc00==0x9bc07c00), 1<<16),
        (next(i for i,w in enumerate(words) if w==RESTORE[1]), 1<<15),
    ]
    # The 9..15 byte PMULL path may load the second word at a dynamic
    # byte offset. Moving it to offset zero changes the overlapping suffix.
    dynamic = next((i for i,w in enumerate(words) if w & 0xffe0fc00 == 0xf8606800), None)
    if dynamic is not None:
        register = words[dynamic] >> 16 & 31
        require(register != 31, "second short load already uses zero offset")
        sites.append((dynamic, (31 ^ register) << 16))
    class Mutant:
        def __init__(self, text=None):
            self.text=text
        def symbol(self,name):
            require(name==symbol,"wrong mutation symbol")
            return address,self.text or code
        def address(self,name):
            return image.address(name)
        def read(self,addr,size):
            data=image.read(addr,size)
            return bytes([data[0]^1])+data[1:] if self.text is None and size==2048 else data
    cases=[Mutant()]
    for i,flip in sites:
        mutated=bytearray(code)
        struct.pack_into("<I",mutated,4*i,words[i]^flip)
        cases.append(Mutant(mutated))
    for candidate in cases:
        try:
            check(candidate,symbol,blocks,finishes)
        except (ValueError,KeyError):
            continue
        raise ValueError("CRC64 edge mutation survived")
    return len(cases)


def wrapper(image,core,helper):
    """Refine the Core CRC64 slice entry from its actual ABI function pointer."""
    from hashlib import sha256

    name = {"module":"frame","name":"crc64_xz"}
    ids = [i for i,fn in enumerate(core["fns"]) if fn["name"]==name]
    require(len(ids)==1, "ambiguous Core CRC64 entry")
    fn = core["fns"][ids[0]]
    require(fn["params"]==[{"local":0,"mode":"Ref"},{"local":1,"mode":"Value"},{"local":2,"mode":"Value"}] and
            fn["ret"]=={"Int":"U64"}, "CRC64 Core ABI mismatch")
    def tree(obj):
        if isinstance(obj,dict):
            if "kind" in obj and "ty" in obj:
                return tree(obj["kind"])
            return {k:tree(v) for k,v in obj.items()}
        return [tree(x) for x in obj] if isinstance(obj,list) else obj
    specs = [i for i,s in enumerate(core["spec_fns"]) if s["name"]=={"module":"frame","name":"checksum"}]
    require(len(specs)==1 and len(fn["ensures"])==1 and tree(fn["ensures"][0]["prop"])==
            {"Binary":["Eq","Result",{"Call":[specs[0],[{"View":{"Local":0}},
             {"Lift":{"Local":1}},{"Lift":{"Local":2}}]]}]}, "Core postcondition differs from the proved checksum")
    start,code = image.core_entries(core)[ids[0]]
    words = list(struct.unpack(f"<{len(code)//4}I",code))
    callee,body = image.symbol("_mk_crc64_xz_copy")
    require(helper["image_sha256"] == sha256(image.data).hexdigest() and
            helper["symbol"]=="_mk_crc64_xz_copy" and helper["function_start"]==callee and
            helper["whole_routine_words"]*4==len(body), "uncertified checksum callee")
    def validate(ws):
        # STP FP/LR; set FP; retain end; SUBS length,end,start. B.LS takes
        # the empty path on precisely start=end under the certified span.
        require(ws[:4]==[0xa9bf7bfd,0x910003fd,0xaa0203e8,0xeb010042] and
                ws[4]&0xff00001f==0x54000009 and ws[5:7]==[0xa9402809,0xeb0a011f] and
                ws[7]&0xff00001f==0x54000009, "incorrect slice descriptor bounds path")
        empty = 4+signed((ws[4]>>5)&0x7ffff,19)
        ok = 7+signed((ws[7]>>5)&0x7ffff,19)
        require(empty>=8 and ok>=8 and ws[empty:empty+3]==[0xd2800000,0xa8c17bfd,0xd65f03c0],
                "empty span does not preserve frame and return zero")
        # end<=length follows from the valid source span; the alternate
        # bounds/fault path therefore cannot run. The tail call reuses LR.
        require(ws[ok:ok+3]==[0x8b010121,0xd2800000,0xa8c17bfd] and
                ws[ok+3]&0xfc000000==0x14000000 and
                start+4*(ok+3+signed(ws[ok+3]&0x3ffffff,26))==callee,
                "wrong slice pointer, copy destination, restored frame or callee")
        return set(range(8))|set(range(empty,empty+3))|set(range(ok,ok+4)), ok
    visited,ok = validate(words)
    for i,bit in [(3,5),(4,0),(5,10),(ok,16),(ok+3,0)]:
        changed = words.copy()
        changed[i] ^= 1<<bit
        try:
            validate(changed)
        except (ValueError,IndexError):
            continue
        raise ValueError("wrapper mutation survived")
    return {"name":"frame::crc64_xz","reachable_words":len(visited),
            "callee":"_mk_crc64_xz_copy","domain":"valid slice descriptor, start <= end <= length; immutable, nonwrapping span",
            "mutation_checks":5}
