"""Lift every reachable instruction of the AArch64 read_length/read_count/get_prefix entries.

The fixed-layout path composes the verified Core/native read_word entry. The
varint path interprets each unrolled digit control block over all 256 bytes,
with symbolic bits for the previously read prefix. The resulting transition
table is replayed against the source loop in Lean.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from crc16 import require, signed
from macho import Image
from text_object import call
from utf8 import Routine

HERE = Path(__file__).resolve().parent
FAIL = "fail"
DONE = "done"
MORE = "more"
ZERO = -1
ONE = -2


def source_action(i, byte):
    if i == 9:
        return DONE if byte == 1 else FAIL
    if byte >= 128:
        return MORE
    return FAIL if i != 0 and byte == 0 else DONE


def accumulator(i):
    # Each label denotes a particular bit of the unconstrained caller memory.
    return [8*j+b for j in range(i) for b in range(7)] + [ZERO]*(64-7*i)


def digit_block(r, entry, i, byte):
    """Return the action, successor and symbolic value at this cutpoint."""
    pc = entry
    available = byte is not None
    loaded = False
    acc = accumulator(i)
    offset = i
    scalar = {}
    has_base = True
    z = None
    for _ in range(42):
        w = r.get(pc)
        if pc == 0x48:
            # The hidden ABI result is {tag:1,pad:7,value:8,next:8}.
            r.fixed(pc,[0xb900051f,0xb800111f,0x5280002b,0x3900010b,0xa900a909,
                        0xa9417bfd,0x910083ff,0xd65f03c0])
            require(loaded and offset==i+1, "wrong success cursor")
            return DONE,None,acc
        if pc == 0xd0:
            r.fixed(pc,[0xa9007d1f,0xf900091f,0xa9417bfd,0x910083ff,0xd65f03c0])
            return FAIL,None,None
        if w == 0xeb02015f:  # CMP X10,X2 (cursor == end)
            if loaded:
                require(offset==i+1 and has_base,"wrong live registers at next digit")
                return MORE,pc,acc
            require(offset==i,"incorrect initial digit cursor")
            z = not available
        elif w & 0xff000010 == 0x54000000:
            cc = w&15
            require(cc in (0,1) and z is not None,"unexpected condition flags")
            if z != bool(cc):
                pc += 4*signed(w>>5&0x7ffff,19)
                continue
        elif w & 0xffe0fc00 == 0x38606800:
            d,n,m = w&31,w>>5&31,w>>16&31
            require(d in (10,12) and n==11 and has_base and available and not loaded,
                    "invalid byte load or clobbered source pointer")
            require((m==1 and i==0) or (m==10 and offset==i),"wrong input byte index")
            scalar[d] = byte
            if d==10:
                offset = None
            loaded = True
        elif w == 0x92401989:  # AND X9,X12,#127
            require(loaded and 12 in scalar,"uninitialized masked byte")
            acc = [8*i+j for j in range(7)] + [ZERO]*57
        elif w == 0x9240198b:  # AND X11,X12,#127 (zero-extended LDRB)
            scalar[11] = scalar[12]&127
            has_base = False
        elif w & 0xffc003ff == 0xb3400189:  # BFM X9,X12,#immr,#imms
            rot, top = w>>16&63, w>>10&63
            shift = (-rot)%64
            require(loaded and 12 in scalar and top<rot and top<8 and shift+top<64,
                    "unmodeled BFM: requires a low byte inserted into the accumulator")
            acc[shift:shift+top+1] = [8*i+j for j in range(top+1)]
        elif w & 0xffc003ff == 0x9100002a:
            offset = w>>10&4095  # ADD X10,X1,#imm (at+offset)
            scalar.pop(10,None)
        elif w & 0x7e000000 == 0x36000000:
            d = w&31
            bit = ((w>>31)<<5) | (w>>19&31)
            if bool(scalar[d]>>bit&1)==bool(w>>24&1):
                pc += 4*signed(w>>5&0x3fff,14)
                continue
        elif w & 0xff000000 in (0x34000000,0x35000000):  # CBZ/CBNZ Wt
            if (scalar[w&31] != 0)==bool(w>>24&1):
                pc += 4*signed(w>>5&0x7ffff,19)
                continue
        elif w & 0xffc003ff == 0x7100015f:  # CMP W10,#imm12
            z = scalar[10]==(w>>10&4095)
        elif w == 0xb2410129:  # ORR X9,X9,#(1<<63)
            acc[63] = ONE
        elif w>>26 == 0b000101:
            pc += 4*signed(w&0x3ffffff,26)
            continue
        else:
            raise ValueError(f"unexpected decoder word {w:08x} at +{pc:x}")
        pc += 4
    raise ValueError("cycle in unrolled prefix digit")


def check_bits(bits,i,byte):
    expected = accumulator(i)
    for j in range(min(7,64-7*i)):
        expected[7*i+j] = 8*i+j
    def concretize(bit):
        if not 8*i<=bit<8*i+8:
            return bit
        return ONE if byte>>(bit-8*i)&1 else ZERO
    require(list(map(concretize,bits))==list(map(concretize,expected)),
            "decoder did not preserve earlier bits and insert exactly this source digit")


def get_prefix(r,read_word):
    # Stash the descriptor (data,len) on the private stack. X8 is an
    # unaliased, writable 24-byte indirect result, preserved across read_word.
    r.fixed(0,[0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x340002a3])
    # All initial rejection edges precede loads. For the first byte,
    # at < end <= len implies at+1 <= end and excludes overflow.
    r.fixed(0x18,[0xeb02003f,0x540005a8,0xf94007e9,0xeb09005f,0x54000548,
                  0xeb02003f,0x54000502,0xf94003eb])
    # Fixed width=8. X0=&private descriptor, X1=at, X2=end and X8=result.
    r.fixed(0x68,[0x910003e0,0x52800103])
    require(call(r,0x70)==read_word, "wrong fixed-width decoder")
    r.fixed(0x74,[0xa9417bfd,0x910083ff,0xd65f03c0])
    entry = 0x38
    rows = []
    for i in range(10):
        next_blocks = set()
        if i:
            require(digit_block(r,entry,i,None)[0]==FAIL, "truncated prefix succeeded")
        row = []
        for byte in range(256):
            action, successor, bits = digit_block(r,entry,i,byte)
            require(action==source_action(i,byte),f"incorrect digit decision at {i}, {byte}")
            if action != FAIL:
                check_bits(bits,i,byte)
            if action == MORE:
                next_blocks.add(successor)
            row.append(action)
        require(len(next_blocks)==int(i<9),"ambiguous or missing continuation")
        if next_blocks:
            entry, = next_blocks
        rows.append(row)
    require(r.seen==set(range(0,4*len(r.words),4)), "uninterpreted bytes in prefix decoder")
    return rows


def wrapper(r,target,dense):
    r.fixed(0,[0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0])
    r.fixed(20,[0x7100087f,0x1a9f17e3] if dense else [0x7100007f,0x1a9f07e3])
    r.fixed(28,[0x910003e0])
    require(call(r,32)==target,"unproved wrapper target")
    r.fixed(36,[0xa9417bfd,0x910083ff,0xd65f03c0])
    return len(r.seen)


def prove(rows,out):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    # Compress solely equal consecutive concrete transition results.
    def expression(row):
        clause = "."+row[-1]
        for j in range(len(row)-2,-1,-1):
            if row[j]!=row[j+1]:
                clause=f"if b < {j+1} then .{row[j]} else {clause}"
        return clause
    code = "\n".join(f"  | {i} => {expression(row)}" for i,row in enumerate(rows))
    body=(HERE/"LengthRead.lean.inc").read_text().replace("-- NATIVE_DIGITS",code)
    src=out/"LengthReadCandidate.lean"
    src.write_text(body)
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(src.with_suffix(".olean")),
                    str(src)],env=env,cwd=formal,check=True)
    subprocess.run(["lake","env","leanchecker","LengthReadCandidate"],env=env,cwd=formal,check=True)


def run(img,core,out):
    names={"read_word","read_length","read_count","get_prefix"}
    fns=[f for f in core["fns"] if f["name"]["module"]=="payload" and f["name"]["name"] in names]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                            ("Word","Layout","Option") for k in ("Struct","Enum"))]
    raw=json.dumps([fns,types],sort_keys=True,separators=(",",":")).encode()
    require(hashlib.sha256(raw).hexdigest()=="4a67a62597276178742dec85b4c299a178b28160e568dac73a8a8117802b8667",
            "Core prefix readers or data types changed")
    entries=img.core_entries(core)
    routines={f["name"]["name"]:Routine(*entries[i]) for i,f in enumerate(core["fns"])
              if f["name"]["module"]=="payload" and f["name"]["name"] in names}
    read=routines["get_prefix"]
    rows=get_prefix(read,routines["read_word"].base)
    result={"payload::get_prefix":len(read.seen)}
    for name in ("read_length","read_count"):
        result["payload::"+name]=wrapper(routines[name],read.base,name=="read_count")
    prove(rows,out)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    # Standalone use establishes the same callee premise as norito.py.
    import sys
    args.output.mkdir(exist_ok=True,parents=True)
    subprocess.run([sys.executable,HERE/"core_verify.py","--core",args.core,"--object",args.artifact,
                    "--only","payload::read_word","--output",args.output/"dependency"],check=True)
    print(run(Image(args.artifact),json.loads(args.core.read_bytes()),args.output))
