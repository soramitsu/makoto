"""A scalar integer oracle for the selected A64 float/integer conversions."""
from dataclasses import dataclass
import json

from operand_proofs import run_checker, serialized
from execution_dimensions import check

FORMATS = {16:(5,10),32:(8,23),64:(11,52)}
MASK = (1<<64)-1
FZ,FZ16,NEP = 1<<24,1<<19,4
IOC,OFC,IXC,IDC = 1,4,16,128
FPCR,FPSR,NZCV,CPTR = 0xd51b4400,0xd51b4420,0xd51b4200,0xd51e1140
JS = 0x1e7e0000
DLOW,DHIGH = 0x9e670000,0x9eaf0000


def rounded(magnitude,shift,negative,mode):
    """Round magnitude / 2^shift. Take direction into account before applying sign."""
    if shift<=0:
        return magnitude<<-shift,False
    q,r = divmod(magnitude,1<<shift)
    if r==0:
        return q,False
    if mode in (0,4):
        half = 1<<(shift-1)
        inc = r>half or (r==half and (mode==4 or bool(q&1)))
    else:
        inc = (mode==1 and not negative) or (mode==2 and negative)
    return q+int(inc),True


def to_integer(bits,fsize,isize,unsigned,mode,fpcr,js):
    expbits,fracbits = FORMATS[fsize]
    negative = bool((bits>>(fsize-1))&1)
    frac = bits&((1<<fracbits)-1)
    exponent = (bits>>fracbits)&((1<<expbits)-1)
    bias = (1<<(expbits-1))-1
    lo = 0 if unsigned else -(1<<(isize-1))
    hi = (1<<isize)-1 if unsigned else (1<<(isize-1))-1
    mask = (1<<isize)-1
    if exponent==(1<<expbits)-1:
        answer = 0 if frac or js else (lo if negative else hi)
        return answer&mask,IOC,0
    if exponent==0 and fpcr&(FZ16 if fsize==16 else FZ):
        return 0,(IDC if frac and fsize!=16 else 0),4 if not (negative or frac) else 0
    raw = frac+(1<<fracbits if exponent else 0)
    shift = bias+fracbits-max(exponent,1)
    value,inexact = rounded(raw,shift,negative,mode)
    if negative:
        value = -value
    overflow = not lo<=value<=hi
    flags = IOC if overflow else IXC if inexact else 0
    if js:
        exact = not overflow and not inexact and not (negative and value==0)
        return value&mask,flags,4 if exact else 0
    return min(max(value,lo),hi)&mask,flags,0


def to_float(bits,isize,fsize,unsigned,mode):
    expbits,fracbits = FORMATS[fsize]
    bias = (1<<(expbits-1))-1
    value = bits&((1<<isize)-1)
    if not value:
        return 0,0
    if not unsigned and value&(1<<(isize-1)):
        value -= 1<<isize
    sign = int(value<0)<<(fsize-1)
    exponent = abs(value).bit_length()-1
    mantissa,inexact = rounded(abs(value),exponent-fracbits,value<0,mode)
    if mantissa==2<<fracbits:
        mantissa >>= 1
        exponent += 1
    if exponent>bias:
        infinity = mode==0 or (mode==1 and value>0) or (mode==2 and value<0)
        top = ((1<<expbits)-1)<<fracbits
        return sign|(top if infinity else top-1),OFC|IXC
    return sign|((exponent+bias)<<fracbits)|(mantissa-(1<<fracbits)),IXC if inexact else 0


@dataclass(frozen=True)
class Form:
    word: int
    tag: int
    name: str
    fsize: int
    isize: int
    op: str
    unsigned: bool
    high: bool
    mode: int
    valid: bool


def classify(word,tag,name):
    i = 64 if word>>31 else 32
    f = (32,64,128,16)[(word>>22)&3]
    r,opcode = (word>>19)&3,(word>>16)&7
    op = opcode>>1
    bit = bool(opcode&1)
    if word==JS:
        return Form(word,tag,name,64,32,"js",False,False,3,True)
    if op==3:
        high = r==1
        valid = (r==0 and f in (16,i)) or (high and i==64 and f==128)
        return Form(word,tag,name,64 if high else f,i,"mov_to_fp" if bit else "mov_to_int",
                    False,high,0,valid)
    check(op==0 or (op in (1,2) and r==0),"unhandled conversion form")
    return Form(word,tag,name,f,i,"to_fp" if op==1 else "to_int",bit,False,4 if op==2 else r,f!=128)


def pack(base,d,n):
    return base|(n<<5)|d


def load_vector(mov,n,low,high=0):
    out = mov(27,low)+[pack(DLOW,n,27)]
    if high:
        out += mov(27,high)+[pack(DHIGH,n,27)]
    return out


def fp_values(width):
    e,m = FORMATS[width]
    bias = (1<<(e-1))-1
    inf = ((1<<e)-1)<<m
    raw = {0,1,2,(1<<m)-1,1<<m,(1<<m)+1,inf-1,inf,inf+1,inf+(1<<(m-1)),inf+(1<<(m-1))+23}
    for exponent in (-1,0,1,2,15,30,31,32,52,62,63,64):
        if exponent>bias:
            continue
        base = (exponent+bias)<<m
        for delta in (-1,0,1,1<<(m-1)):
            raw.add(base+delta)
    for val in (5,7):
        raw.add(((bias+1)<<m)+(val-4)*(1<<(m-2)))
    raw.add(((bias+2)<<m)+(1<<(m-3)))
    if width==64:
        for exp in (31,32):
            for units in (-3,-1,1,3,6):
                numerator = (2<<exp)+units
                power = numerator.bit_length()-1
                raw.add(((bias+power-1)<<m)+(numerator-(1<<power))*(1<<(m-power)))
    return [value|(sign<<(width-1)) for value in sorted(raw) for sign in (0,1)]


def integers(size):
    values = {0,1,2,3,65503,65504,65505,65519,65520,65521,65535,65536}
    for shift in (11,24,31,32,53,63,64):
        if shift<=size:
            for delta in (-3,-1,0,1,3):
                values.add((1<<shift)+delta)
    return sorted({(sign*n)&((1<<size)-1) for sign in (-1,1) for n in values})


def moves(pairs):
    return json.loads(run_checker("reconciliation/mops_trials", ["moves"], [serialized(pairs)]))


def programs(forms):
    # Encode the distinct initializers together so repeated control values
    # and the full binary16 sweep do not require per-word processes.
    requests = {}
    def gather(reg,value):
        requests[reg,value] = None
        return []
    for _ in _programs(forms,gather):
        pass
    words = dict(zip(requests,moves(list(requests)),strict=True))
    yield from _programs(forms,lambda reg,value: words[reg,value])


def _programs(forms,mov):
    entries = list(forms.values())
    for f in entries:
        for disabled in (False,True):
            setup = mov(15,13<<28)+[NZCV|15]
            if disabled:
                setup += mov(16,1<<10)+[CPTR|16]
            yield "disabled" if disabled else "selector",setup+[pack(f.word,3,2)]
    for f in entries:
        if not (f.valid and f.op.startswith("mov")):
            continue
        for d,n in ((1,2),(1,1),(31,1),(1,31),(31,31)):
            code = load_vector(mov,n,0xbff812fed0563f80,0xee117011cab3f989)
            if d!=n:
                code += load_vector(mov,d,0x25ac668900112233,0x9defa0fa66776621)
            if n!=31:
                code += mov(n,0x23456789cdefbda5)
            yield "move",code+[pack(f.word,d,n)]
    for width in FORMATS:
        candidates = [f for f in entries if f.fsize==width and f.valid and f.op in ("js","to_int")]
        for index,value in enumerate(fp_values(width)):
            controls = [0]
            if value&((1<<(width-1))-1) in (0,1,(1<<FORMATS[width][1])-1):
                controls.append(FZ16 if width==16 else FZ)
            for fpcr in controls:
                code = mov(24,13<<28)+[NZCV|24]+load_vector(mov,31,value)
                if fpcr:
                    code += mov(24,fpcr)+[FPCR|24]
                for j,f in enumerate(candidates):
                    code.extend([FPSR|31,pack(f.word,(j+index)%31,31)])
                yield "from_fp",code
    for width in (32,64):
        targets = [f for f in entries if f.valid and f.isize==width and f.op=="to_fp"]
        for source in [*integers(width),None]:
            for merge in (False,True):
                code = load_vector(mov,3,0x1122334455667788,0x99aabbccddeeff00)
                if source is not None:
                    code += mov(2,source|((0xcafe<<48) if width==32 else 0))
                for rm in range(4):
                    code += mov(24,(rm<<22)|(NEP if merge else 0))+[FPCR|24]
                    for f in targets:
                        code.extend([FPSR|31,pack(f.word,3,31 if source is None else 2)])
                yield "merge" if merge else "to_fp",code
    yield "sticky",mov(15,1<<27)+[FPSR|15]+load_vector(mov,0,0x3ff8000000000000)+[
        pack(JS,31,0)]+load_vector(mov,0,0x7ff0000000000000)+[pack(JS,31,0)]

class Machine:
    def __init__(self,forms,counts):
        self.forms = forms
        self.counts = counts
        self.pc = self.tag = self.word = self.nzcv = 0
        self.fpcr = self.fpsr = self.cptr = 0
        self.status = [0]*4
        self.x = [0]*32
        self.v = [0]*32

    def state(self):
        body = [self.pc,self.word,self.tag,self.nzcv,3,1,0,*self.status,self.fpcr,self.fpsr,
                self.cptr,1,1,*self.x[:31]]
        for n in self.v:
            body += [n&MASK,n>>64]
        return body

    def convert(self,f,d,n):
        self.tag = f.tag
        if not f.valid or self.cptr:
            self.counts["bad encoding" if not f.valid else "CPTR_EL3 trap"] += 1
            self.status = [0x02000000 if not f.valid else 0x1fe00000,0,self.pc,0x3cd|(self.nzcv<<28)]
            return
        self.counts[f.op] += 1
        self.counts[f.name+" accepted"] += 1
        flags = 0
        mask = (1<<f.fsize)-1
        source = self.v[n]&mask
        if f.op=="mov_to_fp":
            bits = self.x[n]&mask
            self.v[d] = ((bits<<64)|(self.v[d]&MASK)) if f.high else bits
        elif f.op=="mov_to_int":
            if d!=31:
                self.x[d] = self.v[n]>>64 if f.high else source
        elif f.op=="to_fp":
            answer,flags = to_float(self.x[n],f.isize,f.fsize,f.unsigned,(self.fpcr>>22)&3)
            kept = self.v[d]&~mask if self.fpcr&NEP else 0
            self.v[d] = kept|answer
        else:
            js = f.op=="js"
            answer,flags,nzcv = to_integer(source,f.fsize,f.isize,f.unsigned,f.mode,self.fpcr,js)
            if d!=31:
                self.x[d] = answer
            if js:
                self.nzcv = nzcv
        self.fpsr |= flags
        for name,bit in (("IOC",IOC),("OFC",OFC),("IXC",IXC),("IDC",IDC)):
            if flags&bit:
                self.counts[name] += 1

    def step(self,w):
        check(self.status[0]==0,"continued after exception")
        self.counts["steps"] += 1
        self.word = w
        d,n = w&31,(w>>5)&31
        if w&~1023 in self.forms:
            self.convert(self.forms[w&~1023],d,n)
        elif w&0xff800000 in (0xd2800000,0xf2800000):
            check(d!=31,"move to XZR")
            shift = 16*((w>>21)&3)
            keep = w&0xff800000==0xf2800000
            self.tag = 696 if keep else 698
            bits = (self.x[d]&~(65535<<shift)) if keep else 0
            self.x[d] = bits|(((w>>5)&65535)<<shift)
        else:
            self.tag = 702
            op = w&~31
            if op==FPCR:
                self.fpcr = self.x[d]
            elif op==FPSR:
                self.fpsr = self.x[d]
            elif op==NZCV:
                self.nzcv = (self.x[d]>>28)&15
            elif op==CPTR:
                self.cptr = self.x[d]
            else:
                raise ValueError("unexpected setup instruction "+hex(w))
        self.pc = 0x200 if self.status[0] else self.pc+4
        return self.state()


def exhaustive(forms):
    targets = [f for f in forms.values() if f.op=="to_int" and f.valid and f.fsize==16]
    check(len(targets)==20 and {(f.isize,f.mode,f.unsigned) for f in targets}==
          {(i,m,u) for i in (32,64) for m in range(5) for u in (False,True)},"half coverage")
    tail = [pack(0x1ee70000,31,0)]
    for j,f in enumerate(targets):
        tail += [FPSR|31,pack(f.word,j+1,31)]
    initializers = moves([[0,n] for n in range(1<<16)])
    for start in range(0,1<<16,12):
        code = []
        for n in range(start,min(1<<16,start+12)):
            code.extend(initializers[n])
            code.extend(tail)
        yield "binary16",code
