"""Independent expected reset-to-handler programs and observations for MOPS."""
from collections import Counter
from dataclasses import dataclass
import struct

from execution_dimensions import check


BOUNDARY = 1 << 56
MASK = (1 << 64)-1
BASES = (0x1d000400,0x19000400,0x19c00400,0x1dc00400)
KIND = ("cpy","cpyf","set","setg")
RAM = tuple(range(0x1fc0,0x20c0))+tuple(range(BOUNDARY-32,BOUNDARY))
STATE = struct.Struct("<43Q306s")
EVENT = struct.Struct("<4Q")


def opcode(kind,options,stage,d,n,s):
    return BASES[kind] | (options<<12) | (stage<<(22 if kind<2 else 14)) | (s<<16) | (n<<5) | d


def mov(reg,n):
    check(0<=reg<=30 and 0<=n<=MASK,"move initializer")
    words = [0xd2800000 | reg | (n&0xffff)<<5]
    for shift in (1,2,3):
        bits = (n>>(16*shift))&0xffff
        if bits:
            words.append(0xf2800000 | reg | (shift<<21) | (bits<<5))
    return words


@dataclass(frozen=True)
class Trial:
    kind: int
    option: int
    config: int
    tag: int
    registers: tuple
    dst: int
    count: int
    src: int
    flags: int
    stages: tuple
    label: str
    width: int = 0


def cases(selectors):
    for k,o,tag in selectors:
        for config in (1,2):
            d = 0x2000
            s = 0x2060 if k<2 else 0xb100+9*tag%256
            q = 16 if k==3 else 1
            spec = []
            def add(label,to,n,src=s,stages=(0,1,2),flags=13,zero=False):
                i = (tag+len(spec)*7+config)%30
                regs = (i,(i+9)%31,31 if zero else (i+22)%31,(i+14)%31)
                spec.append(Trial(k,o,config,tag,regs,to,n,src,flags,stages,label))

            for n in ([0,16,32,48,64,128] if k==3 else [0,1,2,7,15,16,17,31,32,63,64]):
                add("ordinary",d,n)
            if k<2:
                add("overlap before",d,31,d+1)
                add("overlap after",d+5,32,d)
                add("same pointer",d,15,d)
                add("source boundary",d,7,BOUNDARY-3,(0,1))
            else:
                add("zero register",d,2*q,0,zero=True)
            add("destination boundary",BOUNDARY-3*q if q==1 else BOUNDARY-q,
                7 if q==1 else 2*q,stages=(0,1))
            add("saturated",d,MASK,stages=(0,))
            add("wrong main option",d,q,stages=(1,),flags=2 if config==1 else 0)
            add("wrong end option",d,q,stages=(2,),flags=2 if config==1 else 0)
            add("nonzero end",d,q,stages=(0,2))
            if k==3:
                add("misaligned pointer",d+1,16,stages=(0,))
                add("misaligned count",d,1,stages=(0,))
                add("misaligned zero",d+1,0)
            yield from spec


def rejects(selectors):
    tags = {(k,o):tag for k,o,tag in selectors}
    for k,o,tag in selectors:
        invalid = {"s=n":(0,1,1), "s=d":(0,1,0), "n=d":(1,1,2),
                   "d=31":(31,1,2), "n=31":(0,31,2)}
        if k<2:
            invalid["s=31"] = (0,1,31)
        for config in (1,2):
            for stage in range(3):
                for label,regs in invalid.items():
                    yield Trial(k,o,config,tag,regs+(3,),0,0,0,0,(stage,),"reject "+label)
                # A SET/SETG first reaches the CPYF/CPY decoder with op1=3.
                # A bad sz must fail there, before its Error_See can retry.
                first = tag if k<2 else tags[3-k,stage*4+o]
                for width in (1,2,3):
                    yield Trial(k,o,config,first,(0,1,2,3),0,0,0,0,(stage,),"reject sz",width)


def seed(t):
    data = bytes((j*73+(j>>1)*11+t.tag*37+t.config*5+t.count)&255 for j in range(len(RAM)))
    tags = bytes((j+t.tag+t.config)%2 for j in range(18))
    return data+tags


def program(t):
    d,n,s,f = t.registers
    if t.label.startswith("reject "):
        return [opcode(t.kind,t.option,t.stages[0],d,n,s)|(t.width<<30)]
    setup = mov(d,t.dst)+mov(n,t.count)
    if s!=31:
        setup += mov(s,t.src)
    setup += mov(f,t.flags<<28)+[0xd51b4200 | f]
    return setup+[opcode(t.kind,t.option,stage,d,n,s) for stage in t.stages]


def input_bytes(t):
    code = program(t)
    return struct.pack("<"+"I"*(2+len(code)),t.config,len(code),*code)+seed(t)


class ExceptionEntry(Exception):
    def __init__(self,esr,far,reason):
        self.esr,self.far,self.reason = esr,far,reason


class Machine:
    def __init__(self,t,counts):
        self.t = t
        self.counts = counts
        self.pc = self.word = self.tag = self.nzcv = 0
        self.status = [0]*4
        self.x = [0]*32
        self.ram = dict(zip(RAM,seed(t)[:len(RAM)],strict=True))
        self.tags = seed(t)[len(RAM):]
        self.events = bytearray()
        self.step = 0

    def snapshot(self):
        mem = bytes(self.ram.values())+self.tags
        return STATE.pack(self.pc,self.word,self.tag,self.nzcv,3,1,0,*self.status,0,*self.x[:31],mem)

    def event(self,wr,a,v):
        self.events.extend(EVENT.pack(self.step,wr,a,v))

    def read(self,a):
        if a>=BOUNDARY:
            raise ExceptionEntry(0x96000000,a,"read abort")
        self.counts["read bytes"] += 1
        self.event(0,a,self.ram[a])
        return self.ram[a]

    def write(self,a,b,v):
        if a>=BOUNDARY:
            raise ExceptionEntry(0x96000040,a,"write abort")
        for offset in range(b):
            check(a+offset in self.ram,"outside observation")
            self.ram[a+offset] = v
            self.event(1,a+offset,v)
        self.counts["written bytes"] += b
        self.counts["completed blocks"] += 1
        if b==16:
            self.counts["SETG granules"] += 1

    def prologue(self):
        t = self.t
        k = t.kind
        d,n,s,_ = t.registers
        dest,size,src = self.x[d],self.x[n],self.x[s]
        threshold = 1<<(55 if k==0 else 63)
        if size>=threshold:
            size = threshold-(16 if k==3 else 1)
        if k==3 and (size%16 or (size and dest%16)):
            raise ExceptionEntry(0x96000061,dest,"alignment")
        forward = k!=0 or dest%BOUNDARY < src%BOUNDARY < (dest+size)%BOUNDARY
        signed = t.config==1
        self.nzcv = 0 if signed else (2 if forward else 10)
        if signed==forward:
            self.x[d] = (dest+size)&MASK
            if k<2:
                self.x[s] = (src+size)&MASK
        self.x[n] = (-size if signed and forward else size)&MASK

    def body(self,stage):
        t = self.t
        k = t.kind
        d,n,s,_ = t.registers
        signed = t.config==1
        count = self.x[n]
        wrong = count!=0 and bool(self.nzcv&2)==signed
        if wrong or (stage==2 and count!=0):
            syndrome = (0x9e000000 | (k>=2)<<24 | (k==3)<<23 | t.option<<19 |
                        (stage==2)<<18 | wrong<<17 | signed<<16 | d<<10 | s<<5 | n)
            raise ExceptionEntry(syndrome,0,"wrong option" if wrong else "nonzero end")
        if not count:
            return
        # The prologue and epilogue size choices are both zero.
        # Use initial addresses plus the ordinal in transfer order.
        reverse = k==0 and (count<1<<63 if signed else bool(self.nzcv&8))
        sign = -1 if signed and not reverse else 1
        total = (count*sign)&MASK
        stride = 16 if k==3 else 1
        check(total<=128 and total%stride==0,"unexpected Main count")
        self.counts[("signed" if signed else "unsigned")+(" reverse" if reverse else " forward")] += 1
        for done in range(0,total,stride):
            off = total-done-stride if reverse else done
            v = self.read(t.src+off) if k<2 else t.src&255
            self.write(t.dst+off,stride,v)
            left = total-done-stride
            self.x[n] = (sign*left)&MASK
            if not signed:
                pos = left if reverse else total-left
                self.x[d] = t.dst+pos
                if k<2:
                    self.x[s] = t.src+pos

    def run(self):
        t = self.t
        code = program(t)
        start = len(code)-len(t.stages)
        output = bytearray(self.snapshot())
        fault = False
        for index,word in enumerate(code):
            check(not fault,"stepped beyond exception")
            self.word = word
            self.step = index+1
            for j in (3,2,1,0):
                self.event(0,self.pc+j,(word>>(8*j))&255)
            if index<start:
                reg = word&31
                check(reg!=31,"invalid initializer")
                if word&0xffffffe0==0xd51b4200:
                    self.tag = 702
                    self.nzcv = (self.x[reg]>>28)&15
                else:
                    shift = 16*((word>>21)&3)
                    insert = word&0xff800000==0xf2800000
                    self.tag = 696 if insert else 698
                    clear = self.x[reg]&~(0xffff<<shift) if insert else 0
                    self.x[reg] = clear|(((word>>5)&0xffff)<<shift)
            else:
                d,n,s,_ = t.registers
                if index==start:
                    check((self.x[d],self.x[n],self.x[s],self.nzcv)==(t.dst,t.count,t.src,t.flags),
                          "initializer mismatch")
                    self.counts["programs"] += 1
                self.tag = t.tag
                stage = t.stages[index-start]
                self.counts[("Prologue","Main","Epilogue")[stage]] += 1
                try:
                    if word>>30:
                        raise ExceptionEntry(0x02000000,0,"bad size")
                    if s==n or s==d or n==d or d==31 or n==31 or (s==31 and t.kind<2):
                        raise ExceptionEntry(0x02000000,0,"bad register")
                    if stage==0:
                        self.prologue()
                    else:
                        self.body(stage)
                except ExceptionEntry as e:
                    self.status = [e.esr,e.far,self.pc,0x3cd|(self.nzcv<<28)]
                    self.counts[e.reason] += 1
                    self.counts["exceptions"] += 1
                    fault = True
            self.pc = 0x200 if fault else self.pc+4
            output.extend(self.snapshot())
        self.counts["instructions"] += len(code)
        self.counts["observations"] += len(code)+1
        self.counts["events"] += len(self.events)//EVENT.size
        if not fault and t.stages==(0,1,2):
            self.counts["complete"] += 1
        return bytes(output),bytes(self.events)


def compare(t,expected,observed):
    for name,a,b in zip(("state","access"),expected,observed,strict=True):
        if a==b:
            continue
        pos = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        size = STATE.size if name=="state" else EVENT.size
        raise ValueError(f"{name} {t} record {pos//size} offset {pos%size} expected "
                         f"{a[pos:pos+16].hex()} got {b[pos:pos+16].hex()}")
