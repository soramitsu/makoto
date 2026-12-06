"""Decode the release get_prefix digit transitions and bind its fixed-width result."""
import struct

from crc16 import logic_mask, signed
from macho import require
from release.container_readers import decoder, fixed_value
from release.utf8_result import intervals
from utf8 import Routine, VerificationError


def classify(r, depth, b):
    """Execute a digit with the actual NZCV controls until continue, reject or complete."""
    x = {13:7*depth,14:b,10:0}
    pc = 0x38
    equal = None
    used = set()
    for _ in range(18):
        if pc in (0x58,0x190,0x1f8):
            return ({0x58:2,0x190:0,0x1f8:1}[pc],used)
        op = r.get(pc)
        used.add(pc)
        d,n,m = op&31,op>>5&31,op>>16&31
        target = pc+4
        if op&0x7f00001f==0x7100001f:
            equal = x[n] == (op>>10&4095)
        elif op&0xff000010==0x54000000:
            require(equal is not None and op&15 in (0,1),'unbound digit condition flags')
            if equal != bool(op&1):
                target = pc+4*signed(op>>5&0x7ffff,19)
        elif op&0x7f800000==0x12000000:
            x[d]=x[n]&logic_mask(op)
        elif op&0xffe0fc00==0x9ac02000:
            x[d]=(x[n] << (x[m]&63)) % 2**64
        elif op&0xffe0fc00==0xaa000000:
            x[d]=x[n]|x[m]
        elif op&0x7e000000==0x36000000:
            bit = (op>>31)*32+(op>>19&31)
            if (x[d]>>bit&1)==(op>>24&1):
                target = pc+4*signed(op>>5&0x3fff,14)
        elif op&0x7e000000==0x34000000:
            if (x[d]!=0)==bool(op>>24&1):
                target = pc+4*signed(op>>5&0x7ffff,19)
        else:
            raise ValueError(f'unknown compact prefix instruction {op:08x} at +{pc:x}')
        pc = target
    raise ValueError('prefix classification failed to reach a loop cutpoint')


def return_bytes(r, start, stop, registers):
    """Interpret every result and stack byte of the selected epilogue."""
    memory={}
    allocated={'stack':16,'result':24}
    regs={31:0,**registers}
    def bytes_of(reg,n):
        value=regs[reg]
        if isinstance(value,list):
            return value[:n]
        if isinstance(value,int):
            return list((value%2**(8*n)).to_bytes(n,'little'))
        return [(value,j) for j in range(n)]
    def slot(area,offset,n,data=None):
        require(area in allocated and 0<=offset<=allocated[area]-n,'unbounded epilogue memory')
        if data is None:
            return [memory[area,offset+i] for i in range(n)]
        for i,b in enumerate(data):
            memory[area,offset+i]=b
    for pc in range(start,stop,4):
        w=r.get(pc)
        d,n=w&31,w>>5&31
        area='stack' if n==31 else regs.get(n)
        if w&0xffc00000 in (0x39000000,0xb9000000,0xf9000000):
            size=1<<(w>>30)
            slot(area,size*(w>>10&4095),size,bytes_of(d,size))
        elif w&0xffe00c00 in (0xb8000000,0xb8400000):
            off=signed(w>>12&511,9)
            if w>>22&1:
                regs[d]=slot(area,off,4)
            else:
                slot(area,off,4,bytes_of(d,4))
        elif w&0xffc00000==0xa9000000:
            off=8*signed(w>>15&127,7)
            slot(area,off,16,bytes_of(d,8)+bytes_of(w>>10&31,8))
        elif w&0xffe00000==0x52800000:
            regs[d]=w>>5&65535
        else:
            raise ValueError(f'unsupported prefix return instruction {pc:x}: {w:08x}')
    return slot('result',0,24)


def shape(r):
    target={8:'result'}
    live=[(k,j) for k in ('value','next') for j in range(8)]
    expected=[1]+[0]*7+live
    zero=[0]*24
    for label,got,want in [
            ('scalar compact failure',return_bytes(r,0x190,0x198,target),zero),
            ('compact success',return_bytes(r,0x1fc,0x210,target|{10:'value',9:'next'}),expected),
            ('fixed success',return_bytes(r,0x164,0x180,target|{12:1,11:'value',13:'next'}),expected),
            ('fixed failure',return_bytes(r,0x164,0x180,target|{12:0,11:0,13:0}),zero)]:
        require(got==want,f'Prefix {label} left different or uninitialized Option bytes')


def lift(base, body):
    r=Routine(base,body)
    expected,_=decoder(r)
    shape(r)
    rows=[]
    for d in range(10):
        tags=[]
        for b in range(256):
            observed,_=classify(r,d,b)
            require(('fail','done','more')[observed]==expected[d][b],'prefix classification differs from decoded branch')
            tags.append(str(observed))
        rows.append(intervals('b',tags))
    s=fixed_value(r)
    # Split after the entire explicit binder, not at its BitVec type.
    expr=s.split(' : BitVec 8) : ',1)[1].split(' = ',1)[0]
    names=' '.join('b'+str(i) for i in range(8))
    projected = f'def observed ({names} : BitVec 8) := {expr}\n'
    fixed = s.replace(expr, 'observed '+names,1).replace('by bv_decide', 'by unfold observed; bv_decide (config := {binaryProofs := false,trimProofs := false})')
    source=('import Lean\nimport Std.Tactic.BVDecide\nnamespace Norito.Release.PrefixImage\n'+projected+fixed+
            'end Norito.Release.PrefixImage\n')
    action = 'def observedAction (d b : Nat) : Nat := '+intervals('d',rows)
    return source,action,r.seen


def controls(base,body):
    checks=[(0x10,1,'compact range order'),(0x3c,1,'tenth-byte guard'),(0x48,1<<10,'low group mask'),
            (0x50,1<<16,'accumulator operand'),(0x54,1<<19,'continuation bit'),(0x188,1,'minimum encoding'),
            (0x190,1<<10,'failure result payload'),(0x200,1<<5,'success tag'),(0x208,1<<10,'terminal result slots'),
            (0x164,1<<12,'fixed reply padding')]
    for pc,mask,name in checks:
        code=bytearray(body)
        op,=struct.unpack_from('<I',body,pc)
        struct.pack_into('<I',code,pc,op^mask)
        try:
            lift(base,code)
        except (ValueError,VerificationError,KeyError,TypeError):
            continue
        raise ValueError('accepted prefix image mutation: '+name)
    return [name for _,_,name in checks]
