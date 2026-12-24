"""Exercise floating-point controls and the first trapping lane on both full builds."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

import concrete_vector_cases as cases
import concrete_vector_convert as convert
import concrete_vector_extra as extra
import integrated_float_reference as fp
import integrated_float_trials as trial
from open_operands import check
from operand_proofs import digest

BITS = (0,1,2,19,24,26)  # FIZ, AH, NEP, FZ16, FZ, AHP


def frame(control,operand):
    base = cases.seeds()[2]
    return (*base[:6],operand&fp.MASK,operand>>64,*base[8:13],control,1<<27)


def expected(form,before):
    # The independent reference already handles FZ and FZ16. FIZ may
    # suppress an additional subnormal and AH disables FZ on A64.
    if form.width==16:
        return convert.answer(form,before)
    ctrl = before[13]
    flush = (ctrl&fp.FZ)!=0 and not ctrl&2
    fiz_only = ctrl&1 and not flush
    control = ctrl if flush else ctrl&~fp.FZ
    source = before[6]|before[7]<<64
    if fiz_only:
        frac = fp.FORMATS[form.width][1]
        for i in range(form.count):
            offset = i*form.width
            if source>>offset & ((1<<(form.width-1))-1) < 1<<frac:
                source &= ~(((1<<form.width)-1)<<offset)
    adjusted = (*before[:6],source&fp.MASK,source>>64,*before[8:13],control,before[14])
    result = convert.answer(form,adjusted)
    return (*result[:6],*before[6:14],result[14])


def trap(form,lane,event):
    width = form.width
    exp,frac = fp.FORMATS[width]
    special = ((1<<exp)-1)<<frac
    # Three halves, represented exactly in every source format.
    half = ((1<<(exp-1))-1)<<frac | (1<<(frac-1))
    token,control = {
        "nan":(special|1,fp.IOC<<8),
        "infinity":(special,fp.IOC<<8),
        "inexact":(half,fp.IXC<<8),
        "denormal":(1,(fp.IDC<<8)|fp.FZ)}[event]
    earlier = lane>0 and event in ("nan","infinity")
    src = (token<<(width*lane)) | (half if earlier else 0)
    state = frame(control|fp.NEP,src)
    code,trace = cases.program(state,[(form.word,form.tag,state)])
    last = list(trial.STATE.unpack(trace[-trial.STATE.size:]))
    syndrome = 0xb2800000 | (control>>8 & 255)
    last[7:11] = [syndrome,0,last[0]-4,0x3cd|(state[12]<<28)]
    last[0] = 0x200
    if earlier:
        last[12] |= fp.IXC
    trace[-trial.STATE.size:] = trial.STATE.pack(*last)
    return event,code,trace,lane


def programs(forms):
    for combination in range(64):
        control = sum(1<<bit for j,bit in enumerate(BITS) if combination>>j&1)
        for operand in (1,0x8000000000000001_0000000180000001,
                        0x7c017e007c00fc00_7ff0000000000001):
            before = frame(control,operand)
            requests = [(f.word,f.tag,expected(f,before)) for f in forms]
            for code,data in cases.groups(before,requests):
                yield "controls",code,data,None
    for form in forms:
        for lane in range(form.count):
            for event in ("nan","infinity","inexact","denormal"):
                if form.width==16 and event=="denormal":
                    continue
                yield trap(form,lane,event)


def execute(forms,binaries):
    check(len(forms)==80 and len({f.tag for f in forms})==40,"wrong FPToFixed selectors")
    counts,index,data = {},[],bytearray()
    def verify(job):
        name,code,expect,lane = job
        raw = trial.words(code)
        for exe in binaries:
            observed = trial.invoke(exe,raw)
            try:
                trial.compare(expect,observed,code)
            except ValueError as error:
                raise ValueError(f"{name} lane={lane} word={code[-1]:08x} {error}") from error
        return name,raw,digest(expect),lane
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name,raw,pin,lane in pool.map(verify,programs(forms)):
            count = counts.setdefault(name,Counter())
            count["programs"] += 1
            count["steps"] += len(raw)//4-1
            count["snapshots"] += len(raw)//4
            index.append((name,len(data),len(raw),pin,lane))
            data.extend(raw)
    return counts,index,bytes(data)
