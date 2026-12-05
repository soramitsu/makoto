"""Check the linked implementations of text::empty and text::assign.

The verifier composes the native valid_utf8 result and native text::copy
memory relation on the actual BL targets. The two caller loans keep the
Text storage, readable input and private native stack disjoint.
"""
import argparse
import json
from pathlib import Path
import os
import subprocess
import tempfile

from core_binding import binding_digest
from crc16 import signed, require
from flow import linkage
from macho import Image
from utf8 import Routine

CAP = 65535
USED = 65536
SIZE = 65544


def call(r, offset):
    w = r.get(offset)
    require(w >> 26 == 0b100101, "expected direct AArch64 BL")
    return r.base+offset+4*signed(w&0x3ffffff,26)


def got(r, offset, reg):
    a,l = r.get(offset),r.get(offset+4)
    require(a & 0x9f00001f == 0x90000000 | reg and
            l & 0xffc003ff == 0xf9400000 | (reg<<5) | reg, "unexpected guard GOT access")
    page=((r.base+offset)&~4095)+4096*signed(((a>>5&0x7ffff)<<2)|(a>>29&3),21)
    return page+8*(l>>10&4095)


def constructor(r,img,imports,probes,observed):
    # Darwin indirect composite result in X8; establish FP=entrySP-16,
    # save X19,X20 and the return state. X9 requests 65552 stack bytes.
    r.fixed(0,[0xa9be4ff4,0xa9017bfd,0x910043fd,0x52800209,0x72a00029])
    require(r.base+0x1c in probes, "stack probe does not resolve to ___chkstk_darwin")
    require(img.bind_names.get(got(r,0x14,16))==("___chkstk_darwin",1,0),"changed stack probe")
    r.fixed(0x1c,[0xd63f0200,0xd14043ff,0xd10043ff,0xaa0803e0])
    guard=got(r,0x2c,8)
    require(img.bind_names.get(guard)==("___stack_chk_guard",1,0),"unknown stack guard")
    r.fixed(0x34,[0xf9400108,0xf81e83a8,0x529fffe8,0x8b080013,0x910023e9,0x91403d28])
    # Symbolic stack addresses are offsets from entrySP, which is arbitrary
    # and aligned. Model native 64-bit address arithmetic relative to this
    # frame; ADD X11,X9,X10 can form a temporary below SP, but every actual
    # STR address must fall inside the live, non-wrapping allocated buffer.
    stack = -32-65552
    scratch = stack+8
    high = scratch+0xf000
    writes = bytearray(CAP)
    def store(offset, n):
        relative=offset-scratch
        require(0<=relative and relative+n<=CAP and not any(writes[relative:relative+n]),
                "out-of-range or duplicate stack store in empty constructor")
        writes[relative:relative+n]=b"\x01"*n
    # Read the encoded signed seed and actual stride; N/Z is tested after the
    # addition. This loop has a single path independent of caller memory.
    w=r.get(0x4c)
    require(w&0xffe0001f==0x9280000a,"expected MOVN X10,imm16")
    counter=signed((~(w>>5&65535))&((1<<64)-1),64)
    r.fixed(0x50,[0x6f00e400,0x8b0a012b])
    offsets=[]
    for pc in range(0x58,0x68,4):
        w=r.get(pc)
        require(w&0xffc003ff==0x3d800160,"expected STR Q0 (zero),[X11,#imm*16]")
        offsets.append(16*(w>>10&4095))
    w=r.get(0x68)
    require(w&0xffc003ff==0xb100014a,"expected ADDS X10,X10,imm12")
    stride=w>>10&4095
    require(stride>0,"nonterminating zero stride")
    r.fixed(0x6c,[0x54ffff41])
    # Fixed-size finite-state proof for every store, not a sample input.
    require(counter<0 and (-counter)%stride==0 and -counter//stride<=CAP,"wrong loop termination")
    observed["batch"]=[(counter+offset,16) for offset in offsets]
    observed["stride"]=stride
    observed["times"]=-counter//stride
    observed["tail"]=[]
    while counter:
        for offset in offsets:
            store(scratch+counter+offset,16)
        counter+=stride

    r.fixed(0x70,[0x6f00e400])
    r.fixed(0x78,[0x6f00e401])
    for pc,width,shape in [(0x74,16,0x3d800100),(0x7c,16,0x3d800100),(0x80,16,0x3d800100),
                           (0x84,8,0xfd000101),(0x88,4,0xb900011f),(0x8c,2,0x7900011f),
                           (0x90,1,0x3900011f)]:
        w=r.get(pc)
        require(w&0xffc003ff==shape,"wrong final zero-store source, width or base")
        address=high+(w>>10&4095)*width
        store(address,width)
        observed["tail"].append((address-scratch,width))
    require(all(writes) and scratch+CAP <= -40, "stack bytes uninitialized or changed the canary")
    # X0 still holds hidden result, X1=SP+8, and W2=65535. The checked
    # ranges give memcpy exactly all initialized bytes. X19=returned+65535.
    r.fixed(0x94,[0x910023e1,0x529fffe2])
    require(imports.get(call(r,0x9c))=="_memcpy","empty uses wrong copy")
    r.fixed(0xa0,[0x3900027f,0xf800127f,0xf85e83a8])
    # STRB zero at +65535 fills the alignment byte; STUR XZR at +65536
    # initializes the usize field. No output write exceeds the 65544-byte object.
    require(got(r,0xac,9)==guard,"canary checked against a different symbol")
    r.fixed(0xb4,[0xf9400129,0xeb08013f,0x540000c1,0x914043ff,0x910043ff,0xa9417bfd,0xa8c24ff4,
                  0xd65f03c0])
    # Under the runtime's stable stack guard and disjoint return buffer,
    # the stack protector failure call is unreachable.
    require(imports.get(call(r,0xd4))=="___stack_chk_fail","unexpected stack failure handler")
    require(r.seen==set(range(0,0xd8,4)),"incomplete empty constructor")
    return len(r.seen)-1


def assign(r,validator,copier,observed):
    # Allocate 64 private bytes, save X19/X20/FP/LR, and copy the input
    # descriptor to SP+16. Its length survives both calls in callee-save X20.
    r.fixed(0,[0xd10103ff,0xa9024ff4,0xa9037bfd,0x9100c3fd,0x3dc00020,0x3d8007e0,0xf9400ff4])
    ops=r.get(0x1c), r.get(0x20)
    require(ops==(0xd350fe88,0xb40000c8),"incorrect Text capacity predicate or edge")
    # UBFM X8,X20,#16,#63 (LSR #16) is zero iff unsigned length <= 65535.
    # Oversized returns false immediately, having written only private stack.
    restore=[0xa9437bfd,0xa9424ff4,0x910103ff,0xd65f03c0]
    r.fixed(0x24,[0x52800000,*restore])
    # X19 = mutable value. Validate (&privateInputCopy, 0, n) with the exact
    # checked function. Its only writes are to its own private frame; it
    # preserves the entire caller frame and both saved registers.
    r.fixed(0x38,[0xaa0003f3,0x910043e0,0xd2800001,0xaa1403e2])
    require(call(r,0x48)==validator, "assignment changed UTF-8 validator")
    r.fixed(0x4c,[0x34fffee0]) # CBZ W0, restore/return (original false result)
    # X0=&(value,65535), X1=0, X2=&(src,n), X3=n. Both slice descriptors
    # are private and disjoint from the copied data. The true branch has
    # n<=65535, so every bound of copy's proven disjoint-buffer case holds.
    r.fixed(0x50,[0x529fffe8,0xa90023f3,0x910003e0,0x910043e2,0xd2800001,0xaa1403e3])
    require(call(r,0x68)==copier,"assignment changed copy destination")
    # MOVZ W8,#1,LSL #16; STR X20,[X19,X8]. This writes exactly the used
    # length after the copy. The postfix returns true and restores the ABI.
    r.fixed(0x6c,[0x52a00028,0xf8286a74,0x52800020,*restore])
    require(r.seen==set(range(0,0x88,4)),"incomplete assignment")
    observed["shift"]=(ops[0]>>16)&63
    used=r.get(0x6c)
    observed["used"]=((used>>5)&65535) << (16*((used>>21)&3))
    return len(r.seen)


def release_assign(r, validator, imports, observed):
    # Save the full descriptor in private stack, retain n in X20 and the
    # destination in X19 across the validator and the inlined copy.
    restore = [0xa9427bfd,0xa9414ff4,0x9100c3ff,0xd65f03c0]
    r.fixed(0,[0xd100c3ff,0xa9014ff4,0xa9027bfd,0x910083fd,0x3dc00020,0x3d8003e0,0xf94007f4,
               0xd350fe88,0xb40000c8,0x52800000,*restore])
    r.fixed(0x38,[0xaa0003f3,0x910003e0,0xd2800001,0xaa1403e2])
    require(call(r,0x48)==validator, "changed release Text validator")
    r.fixed(0x4c,[0x34fffee0,0xb4000794,0xf94003e1,0xeb01027f,0x54000720,
                  0xcb130028,0xeb010269,0x9a888128,0xeb14011f,0x54000182])
    # CBZ n bypasses copying. For n>0 the disjoint loans imply d != s.
    # SUB s-d; SUBS d-s; CSEL HI selects their unsigned distance. The
    # release_copy_route theorem rules out falling through to overlapping copy.
    r.fixed(0xa0,[0xaa1303e0,0xaa1403e2])
    require(imports.get(call(r,0xa8))=="_memcpy", "wrong release Text copy target")
    r.fixed(0xac,[0x14000025])
    r.fixed(0x140,[0x52a00028,0xf8286a74,0x52800020,*restore])
    observed["shift"]=(r.get(0x1c)>>16)&63
    observed["used"]=((r.get(0x140)>>5)&65535) << (16*((r.get(0x140)>>21)&3))
    require(r.seen==set(range(0,0x74,4))|set(range(0xa0,0xb0,4))|set(range(0x140,0x15c,4)),
            "incomplete release Text assignment")
    return len(r.seen)


def prove(observed,out):
    here=Path(__file__).resolve().parent
    formal=here.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    base=out/"TextObjectCandidate.lean"
    batch=", ".join(f"(i*{observed['stride']}+{a},{b})" for a,b in observed["batch"])
    tail=", ".join(f"({a},{b})" for a,b in observed["tail"])
    base.write_text(f"""import TextObject
open Norito.Native.TextObject
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def intervals : List (Nat × Nat) :=
  ((List.range {observed['times']}).flatMap fun i => [{batch}]) ++ [{tail}]
theorem total : covering 0 intervals = some 65535 := by decide +kernel
theorem initialized (m : Memory) (s : Nat) :
    stores m s intervals = zeroRange m s 65535 := by
  simpa using stores_cover m s 0 65535 intervals total
theorem returned (m : Memory) (s d : Nat) :
    zeroRange (Makoto.NativeLoops.Suffix.move (stores m s intervals) s d 65535) (d+65535) 9 =
      zeroRange (stores m s intervals) d 65544 := by
  rw [initialized, constructor]
theorem assigned (m : Memory) (s d n : Nat) (valid : Bool) (sep : s+n ≤ d ∨ d+n ≤ s) :
    nativeAssign {observed['shift']} {observed['used']} m s d n valid = sourceAssign m s d n valid :=
  assignment m s d n valid sep
""")
    for module,loc in [("TextCopy",here),("TextObject",here),("TextObjectCandidate",out)]:
        subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(loc),"-o",str(out/(module+".olean")),
                        str(loc/(module+".lean"))],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","TextObjectCandidate"],cwd=formal,env=env,check=True)


def bind(core):
    fns=[f for f in core["fns"] if f["name"]["module"]=="text" and f["name"]["name"] in ("empty","assign")]
    ty=next(t for t in core["types"] if t.get("Struct",{}).get("name")=={"module":"text","name":"Text"})
    require(binding_digest(core, {"fns":fns, "type":ty}) == "316ef045151a5d0494a638974e459e73c9606b40dc12a7b1bed2dfe33e88cefc",
            "Text ABI or Core object operations changed")


def run(image,core,out=None,*,release=False):
    """Compose the actual call targets after utf8 and text_copy pass on this image."""
    bind(core)
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    entries=image.core_entries(core)
    imports,probes=linkage(image)
    observed={}
    empty=constructor(Routine(*entries[ids["text","empty"]]),image,imports,probes,observed)
    routine=Routine(*entries[ids["text","assign"]])
    validator=entries[ids["simdutf8","valid_utf8"]][0]
    assigned=(release_assign(routine,validator,imports,observed) if release else
              assign(routine,validator,entries[ids["text","copy"]][0],observed))
    if out is not None:
        out=Path(out).resolve()
        out.mkdir(exist_ok=True,parents=True)
        prove(observed,out)
    else:
        with tempfile.TemporaryDirectory(prefix="text-object-proof-") as work:
            prove(observed,Path(work).resolve())
    return {"text::empty":empty,"text::assign":assigned}


if __name__=="__main__":
    import text_copy
    import utf8
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    image=Image(args.artifact)
    core=json.loads(args.core.read_bytes())
    utf8.run(image,core)
    with tempfile.TemporaryDirectory(prefix="text-copy-dependency-") as directory:
        text_copy.run(image,core,Path(directory))
    print(run(image,core,args.output))
