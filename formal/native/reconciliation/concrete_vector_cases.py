"""Input programs and expected whole-state transitions for AdvSIMD."""
from collections import Counter
import struct

import integrated_float_reference as fp
import integrated_float_trials as trial
from integrated_memory_trials import mov
from open_operands import check

HOST = struct.Struct("<16Q")
SETUP = {w:fp.classify(w,295,"fmov") for w in (fp.DLOW,fp.DHIGH)}


def seeds():
    return [
        (0,)*15,
        (0x1234,0x1020,0x3040,0x5060,
         0x3e003e003e003e00,0x4000400040004000,0x4000400040004000,0x4400440044004400,
         0xc000c000c000c000,0x3800380038003800,0x3c003c003c003c00,0xc000c000c000c000,13,0,0),
        (0x6789,0xffeeddccbb998877,0x7fff8000ffff0102,0x3f8000003e009001,
         0x9572664c7a4f1b30,0x213409157a13f801,0x0182d34405f62718,0xa79cfcb554875cb2,
         0x0807462514830201,0xe47201f10d0c0ba9,0xdeed2000a201f1b1,0xe0111b93ffd08b12,9,0,0),
        (0xfff1,0xff80fffe00007ff1,0x1122334455667788,0x0123456789abcdef,
         0x7fff8000ffff0000,0x807fff0000ff7f80,0x80007fff7e000001,0xffc000007f800000,
         0x7c00fc007bfffffe,0xfefdfcffff8100ff,0x4010000000000000,0x0001000178000101,6,0,1<<27)]


def init(frame):
    code = []
    for n in (1,2,3):
        code.extend(mov(n,frame[n]))
        code.extend(fp.load_vector(n,frame[4+2*n],frame[5+2*n]))
    for n,v in enumerate((frame[4],frame[5],frame[12]<<28,frame[14],frame[13]),4):
        code.extend(mov(n,v))
    return code+[fp.FPCR|8]


def reset(frame):
    return mov(0,frame[0])+[fp.pack(fp.DLOW,0,4),fp.pack(fp.DHIGH,0,5),fp.NZCV|6,fp.FPSR|7]


def apply(machine,word,tag,result):
    machine.word,machine.tag = word,tag
    machine.pc += 4
    machine.x[:4] = result[:4]
    for j in range(4):
        machine.v[j] = result[4+2*j] | (result[5+2*j]<<64)
    machine.nzcv,machine.fpcr,machine.fpsr = result[12:]


def program(frame,requests):
    m = fp.Machine(SETUP,Counter())
    code = []
    expected = bytearray(trial.STATE.pack(*m.state()))
    def emit(seq):
        for w in seq:
            code.append(w)
            expected.extend(trial.STATE.pack(*m.step(w)))
    emit(init(frame))
    for word,tag,result in requests:
        emit(reset(frame))
        check(len(result)==15,"wrong state projection")
        code.append(word)
        apply(m,word,tag,result)
        expected.extend(trial.STATE.pack(*m.state()))
    check(len(code)<=512,"trial program length")
    return code,expected


def groups(frame,requests):
    for i in range(0,len(requests),64):
        yield program(frame,requests[i:i+64])

def trap(word,tag,disabled):
    m = fp.Machine(SETUP,Counter())
    code = mov(1,1<<10)+[fp.CPTR|1] if disabled else []
    trace = bytearray(trial.STATE.pack(*m.state()))
    for w in code:
        trace.extend(trial.STATE.pack(*m.step(w)))
    m.status = [0x1fe00000 if disabled else 0x02000000,0,m.pc,0x3cd]
    m.pc,m.word,m.tag = 0x200,word,tag
    trace.extend(trial.STATE.pack(*m.state()))
    return "disabled" if disabled else "invalid",code+[word],trace
