"""Exact lane arithmetic for the three shared scalar and vector conversions."""
from collections import Counter
from dataclasses import dataclass

import concrete_vector_cases as cases
import concrete_vector_extra as extra
import concrete_vector_select as select
import integrated_float_reference as fp
import integrated_float_trials as native
from integrated_memory_trials import mov
from open_operands import check


@dataclass(frozen=True)
class Form:
    word: int
    tag: int
    width: int
    count: int
    to_float: bool
    unsigned: bool
    mode: int


def classify(word,row):
    opcode = row["k"]
    width = 16 if "_fp16_conv_" in row["inner"] else (32<<((word>>22)&1))
    scalar = row["inner"].endswith("_sisd")
    count = 1 if scalar else (128 if word&(1<<30) else 64)//width
    if not scalar and count==1:
        return None
    convert = row["execute"]==select.CONVERTERS[2]
    tie = row["execute"]==select.CONVERTERS[1]
    mode = -1 if convert else 4 if tie else 2*((word>>12)&1)+((word>>23)&1)
    unsigned = bool(word&(1<<29))
    expected = (("u" if unsigned else "s")+"cvtf" if convert else
                "fcvt"+"npmza"[mode]+("u" if unsigned else "s"))
    check(opcode==expected and word&1023==32,"unexpected conversion selector")
    return Form(word,row["tag"],width,count,convert,unsigned,mode)


def forms(words):
    out,rejected = {},[]
    for w,r in words.items():
        if r["execute"] in select.CONVERTERS:
            form = classify(w,r)
            if form is None:
                rejected.append(w)
            else:
                out[w] = form
    check(len(rejected)==12 and len(out)==96 and len({f.tag for f in out.values()})==48,
          "conversion inventory")
    return out,rejected


def lanes(f,source,destination,control):
    size = f.width
    mask = (1<<size)-1
    flags = 0
    result = destination&~mask if f.count==1 and control&fp.NEP else 0
    for i in range(f.count):
        bits = (source>>(size*i))&mask
        if f.to_float:
            value,raised = fp.to_float(bits,size,size,f.unsigned,(control>>22)&3)
        else:
            value,raised,_ = fp.to_integer(bits,size,size,f.unsigned,f.mode,control,False)
        flags |= raised
        result |= value<<(size*i)
    return result,flags


def answer(f,frame):
    d,n,_,_ = extra.elements(frame)
    value,flags = lanes(f,n,d,frame[13])
    row = extra.result(frame,value)
    return (*row[:-1],frame[-1]|flags)


def samples(forms):
    for base in cases.seeds()[1:]:
        for rounding in range(4):
            frame = (*base[:13],fp.NEP|(rounding<<22),base[14])
            req = [(w,f.tag,answer(f,frame)) for w,f in forms.items()]
            for code,expected in cases.groups(frame,req):
                yield "merge",code,expected


def half_program(spec):
    count,start,end,targets = spec
    machine = fp.Machine(cases.SETUP,Counter())
    code = []
    trace = bytearray(native.STATE.pack(*machine.state()))
    for i in range(start,end,count):
        # Every complete pass visits [0,65536) in ascending lane order.
        source = sum((i+j)<<(16*j) for j in range(count))
        seq = mov(0,source&fp.MASK)+[fp.pack(fp.DLOW,1,0)]
        if count==8:
            seq += mov(0,source>>64)+[fp.pack(fp.DHIGH,1,0)]
        for word in seq:
            code.append(word)
            trace.extend(native.STATE.pack(*machine.step(word)))
        for f in targets:
            code.extend((fp.FPSR|31,f.word))
            trace.extend(native.STATE.pack(*machine.step(fp.FPSR|31)))
            machine.pc += 4
            machine.word,machine.tag = f.word,f.tag
            machine.v[0],machine.fpsr = lanes(f,machine.v[1],machine.v[0],0)
            trace.extend(native.STATE.pack(*machine.state()))
    check(len(code)<=512,"exhaustive program length")
    return "half"+str(count),code,trace


def sweep(forms):
    for count in (1,4,8):
        targets = [f for f in forms.values() if f.width==16 and f.count==count]
        check(len(targets)==12 and {(f.mode,f.unsigned) for f in targets}==
              {(m,u) for m in range(-1,5) for u in (False,True)},"half modes")
        step = count*15
        for start in range(0,65536,step):
            yield count,start,min(start+step,65536),targets
