"""Refine the atomic strided array reader, writer and encoder wrapper.

The valid Fixed, Compact and Dense discriminants specialize all loop bodies to
one of three concrete strides. Each steady-state access is relative to a
symbolic iteration cursor; Lean proves the whole-buffer guards, progress and
composition of the emitted finite field recipes for arbitrary element counts.
"""
from core_binding import binding_digest
from itertools import product
from pathlib import Path
import os
import subprocess

from collection_calls import Ptr, bytes_of
from crc16 import require
from span_calls import Caller
from utf8 import Routine

HERE=Path(__file__).resolve().parent
STRIDES=(9,2,1)


def fixed(r,pc,words):
    r.fixed(pc,[int(w,16) for w in words.split()])


def write_paths(r):
    # Establish the private frame; CINC and CSEL implement [9,2,1]. The
    # UDIV compares n <= (len-pos)/stride after SUBS excluded pos>len.
    fixed(r,0,"""a9bb67fa a9015ff8 a90257f6 a9034ff4 a9047bfd 910103fd f9400408 7100045f
                 52800029 9a891529 7100005f 5280012a 9a890149 eb01010b 540000a3 f940046a
                 9ac9096b eb0b015f 54000129 d2800000 d2800001 a9447bfd a9434ff4 a94257f6
                 a9415ff8 a8c567fa d65f03c0 f940000c f940006b d100052d 7100085f 54000f62""")
    # For Fixed and Compact the wide zero-store preparations affect only
    # scratch registers. X14=0, X13=stride-1, X16=stride-2, W0=1. No
    # memory access occurs in this prelude, even for an empty input slice.
    fixed(r,0x80,"""d280000e d1000d2f d1000930 927ae611 b2400222 927d0a03 927df204 b2400085
                    8b0c0020 91008406 91000587 cb0403f3 d1000514 cb0803f5 52800020 6f00e400
                    52800816 eb01011f 9a813117 cb170298 eb0f031f 9a8f3318 aa3703f9 8b190119
                    eb0f033f 9a8f3339""")
    # i==n returns Some(cursor). Otherwise i<n gives len-cursor>=stride,
    # so both fallback branches are impossible. The first STRB writes 1.
    fixed(r,0xe8,"""eb0a01df 54fffb40 eb01011a 54000143 eb1a01bf 54000108 38216980 f10005bf
                    54000860 f100221f 540001a2 52800038 14000039""")
    # Fixed has stride-2=7<8, so the short zero-fill loop is chosen. Its
    # immediate seed and pointer increments are interpreted below. Compact
    # branches past the fill because its prefix has just one byte.
    fixed(r,0x1fc,"cb1801b7 8b180198 38216b1f")
    inc=r.get(0x208)
    dec=r.get(0x20c)
    require(inc&0xffc003ff==0x91000318 and dec&0xffc003ff==0xf10002f7,"unexpected header loop")
    fixed(r,0x210,"54ffffa1")
    # Advance cursor before storing byte[i] at cursor-1. On the valid
    # iteration domain it is positive, representable and cursor-1<len.
    fixed(r,0x214,"""ab090021 54000782 b40008a1 d1000437 eb0802ff 54000982 386e6978 38376998
                    8b0900c6 b10005ce 54fff443""")
    # Dense has stride=1, so X12+=stride-1 changes nothing. The dedicated
    # loop increments the source pointer instead of retaining an index.
    fixed(r,0x268,"""b40002ea 8b0d018c 52800020 ab01012d 54000482 b40005ad 8b01012d d10005ad
                    eb0801bf 54000662 8b09002d 3840156e 3821698e aa0d03e1 f100054a 54fffe81
                    aa0d03e1 a9447bfd a9434ff4 a94257f6 a9415ff8 a8c567fa d65f03c0 52800020
                    a9447bfd a9434ff4 a94257f6 a9415ff8 a8c567fa d65f03c0""")
    plans=[]
    for stride in STRIDES:
        # Data denotes the arbitrary immutable source byte in this iteration.
        cells={stride-1:None}
        if stride>1:
            cells[0]=1
            start=(r.get(0x114)>>5)&65535
            pos=start
            left=stride-1-start
            while left>0:
                require(pos not in cells and 0<=pos<stride,"overlapping or out-of-range header write")
                cells[pos]=0
                pos+=inc>>10&4095
                step=dec>>10&4095
                require(0<step<=left,"nonterminating or wrapping zero-fill counter")
                left-=step
        require(sorted(cells)==list(range(stride)),"missing record byte")
        plans.append([cells[i] for i in range(stride)])
    return plans


def read_paths(r):
    # The caller's two slice descriptors are read only for their base/len.
    # All bad at/end/len or count guards return None before any buffer store.
    fixed(r,0,"""a9bf7bfd 910003fd aa0003e9 d2800000 7100047f 52800028 9a881508 7100007f
                 5280012a 9a88014a eb01004d 540001c3 f940052b aa0003e8 eb0b005f 540000e8
                 f940048c 9aca09a8 eb08019f 54000149 d2800000 d2800008 aa0803e1 a8c17bfd
                 d65f03c0 aa0003e8 aa0803e1 a8c17bfd d65f03c0""")
    # UMULH and checked ADD cannot trap after the division bound. X8 is
    # the final cursor pos+n*stride, X11 the data length and X12 the count.
    fixed(r,0x74,"""9bca7d88 b50010a8 9b0a7d88 ab010108 54001182 f940012d f9400089 7100047f
                    54000508 f100055f 54000480 8b0d014e d10009ce aa0103ef eb0801ff 54000422
                    d2800010 aa0a03f1 aa0e03e0""")
    # At cursor c, input prefix bytes are read from c+stride-2 down to c.
    # The bounds guards precede each LDRB. All header checks finish before
    # branching into the extraction pass; e.g. a bad last header writes no output.
    fixed(r,0xc0,"""8b1101e2 d1000842 eb0f005f 540007c3 eb0b005f 54000642 d378de10 386f6802
                    aa020210 d1000400 d1000631 f100063f 54fffe81 f100061f 54fffac1 ab0a01ef 54fffd63""")
    # Dense branches directly to +0x134 and has no headers. The guard at
    # +0x12c is impossible (only tested with layout<=1 and stride==1).
    # X15 is c-1 *modulo* the word size, including c=0 at the first byte.
    # All addressing adds are modular and the effective addresses below are
    # the proven natural offsets c and c+stride-1.
    fixed(r,0x134,"""b40002cc d280000e 8b0a01ad d100042f 52800020 9bca7dd0 b5000510 910005f0
                     eb01021f 540005e3 8b0f0151 eb10023f 540006c3 eb0b023f 540007c2 386f69b0
                     382e6930 910005ce 8b0a01ef eb0e019f 54fffe21 17ffffb4 52800020 aa0803e1
                     a8c17bfd d65f03c0""")
    # Symbolic 64-bit lanes from LSL/ORR: after the descending loop, lane j
    # is precisely the byte at c+j (or zero in each unfilled high lane).
    checks=[]
    for stride in STRIDES:
        if stride==1:
            checks.append([])
            continue
        count=stride
        ptr=stride-2
        lanes=[None]*8
        while count!=1:
            require(0<=ptr<stride-1,"header read beyond record")
            shift=(64-((r.get(0xd8)>>16)&63))%64
            require(shift%8==0 and 0<shift<64,"invalid byte shift")
            lanes=([None]*(shift//8)+lanes)[:8]
            require(lanes[0] is None,"unmasked header byte")
            lanes[0]=ptr
            count-=r.get(0xe8)>>10&4095
            ptr-=r.get(0xe4)>>10&4095
            require(count>=1,"invalid header loop count")
        require(lanes==list(range(stride-1))+[None]*(9-stride),"invalid byte order or truncated header")
        checks.append(lanes[:stride-1])
    return checks


class ArrayCaller(Caller):
    def extra(self,w):
        if w==0xfa400904: # CCMP X8,#0,#4,EQ: CSET NE iff compact && n!=0
            self.cmp=self.order(self.x[8],0) if self.cc(0) else 0
            return True
        return super().extra(w)

    def branch_link(self,address,target):
        x=self.x
        require(address==target and self.read(x[0],16)==self.read(Ptr("desc"),16)
                and self.read(x[3],16)==self.read(Ptr("srcDesc"),16)
                and (x[1],x[2])==("pos",self.layout),"incorrect array writer call")
        self.events.append("array")
        self.x={i:v for i,v in x.items() if 19<=i<=29 or i==31}
        self.x.update({0:self.ok,1:"final" if self.ok else 0,30:"continuation"})
        self.cmp=None
        self.q={}

    def verify(self):
        state=self.original.copy()
        if not self.failed:
            if self.ok:
                state[16:24]=bytes_of("final",8)
                if self.layout==1 and not self.empty:
                    state[25]=1
            else:
                state[24]=1
        require(self.x[0]==0 and self.read(Ptr("state"),40)==state and self.events==([] if self.failed else ["array"]),
                "invalid array writer state or delegation")
        return int(not self.failed)+2*state[24]+4*state[25]


def bind(core):
    names={("payload",n) for n in ("get_le","put_le","array_stride","read_array","write_array")}|{("encoder","write_array")}
    fns=[f for f in core["fns"] if (f["name"]["module"],f["name"]["name"]) in names]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                           ("Writer","Layout","Option") for k in ("Struct","Enum"))]
    require(binding_digest(core, [fns, types]) == "83ac69ce81e0be6f01663dbf629bf87024839cd4809749a2c49efe5760f60155",
            "Core array operations or data types changed")
    return {(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}


def run(img,core,out,writer=write_paths,reader=read_paths):
    ids=bind(core)
    entries=img.core_entries(core)
    write,decode,enc=(Routine(*entries[ids[k]]) for k in (("payload","write_array"),("payload","read_array"),("encoder","write_array")))
    records=writer(write)
    checks=reader(decode)
    rows=[]
    for layout,empty,ok,failed,mark in product(range(3),range(2),range(2),range(2),range(2)):
        state=ArrayCaller("encoder","write_array",layout,0,0,empty,ok,0,failed,mark)
        state.exec(enc,write.base)
        rows.append(state.verify())
    require(len(enc.seen)==len(enc.words),"unhandled encoder array instruction")
    prove(records,checks,rows,out)
    return {"payload::write_array":len(write.seen),"payload::read_array":len(decode.seen),"encoder::write_array":len(enc.seen)}


def prove(records,checks,rows,out):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    def piece(plan):
        return "["+",".join("none" if x is None else f"some {x}" for x in plan)+"]"
    code="\n".join(f"  | {i} => {piece(plan)}" for i,plan in enumerate(records))+"\n  | _ => []"
    source=(HERE/"Arrays.lean.inc").read_text().replace("--RECORDS",code).replace("--ENCODER",str(rows))
    for i,positions in enumerate(checks[:2]):
        args=" ".join(f"(b{p} : Fin 256)" for p in positions)
        number=" + ".join(f"b{p}.val*{256**lane}" for lane,p in enumerate(positions))
        expected=" ∧ ".join(f"b{p}.val={int(p==0)}" for p in range(STRIDES[i]-1))
        source+=f"\ntheorem header_{i} {args} : ({number} = 1) ↔ ({expected}) := by omega\n"
    fn=out/"ArrayCandidate.lean"
    fn.write_text(source)
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(fn.with_suffix(".olean")),
                    str(fn)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","ArrayCandidate"],cwd=formal,env=env,check=True)
