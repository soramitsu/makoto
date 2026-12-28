"""Verify length-prefixed slices, string validation and tagged writer call sites."""
from core_binding import binding_digest
from itertools import product
from pathlib import Path
import os
import subprocess

from collection_calls import State, Ptr, bytes_of, option
from crc16 import require
from flow import linkage
from text_object import call
from utf8 import Routine

HERE=Path(__file__).resolve().parent


def put_span(r,prefix,imports):
    # The original &mut output and &input are live, nonwrapping, disjoint
    # loans. X19=len(input), X21=len(out); scratch descriptor at SP.
    r.fixed(0,[0xd10103ff,0xa90157f6,0xa9024ff4,0xa9037bfd,0x9100c3fd,
               0x3dc00000,0x3d8003e0,0xf9400473])
    # The prefix-width loop is the same recurrence proved in LengthWrite.
    r.fixed(0x20,[0x340001c2,0x52800028,0xf102027f,0x540000c3,0xaa1303e9,
                  0xd34efd2a,0xd347fd29,0x91000508,0xb5ffffaa])
    # Carry/CCMP test at<=len and width<=len-at. No prior caller writes.
    r.fixed(0x44,[0xf94007f5,0xeb0102a9,0xfa492102,0x540000e9,0x14000027])
    r.fixed(0x58,[0x52800108,0xf94007f5,0xeb0102a9,0xfa492102,0x54000448])
    # ADDS excludes wrap of at+width. The next test proves remaining>=size,
    # hence the checked BL always succeeds with next exactly at+width.
    r.fixed(0x6c,[0xab010108,0x54000d22,0xeb0802a8,0xfa482262,0x540003a8,
                  0xf9400074,0x910003e0,0xaa1303e3])
    require(call(r,0x8c)==prefix,"wrong prefix producer")
    r.fixed(0x90,[0xf2401c1f,0x540002e0,0xf94003e8,0xeb0102a9,0xb4000373,0x54000343,0xeb09027f,
                  0x54000308,0x8b010100,0xeb14001f,0x540008a0,0xcb000289,0xeb14000a,
                  0x9a898149,0xeb13013f,0x540003c2])
    # On positive disjoint ranges the CSEL chooses the *nonwrapping*
    # subtraction (absolute distance) and B.HS goes to the memcpy block.
    # Zero sizes branch through +0x10c and never dereference either pointer.
    restore=[0xa9437bfd,0xa9424ff4,0xa94157f6,0x910103ff,0xd65f03c0]
    r.fixed(0xf0,[0xd2800000,0xd2800001,*restore])
    r.fixed(0x10c,[0xb4000613])
    r.fixed(0x144,[0xaa0103f5,0xaa1403e1,0xaa1303e2])
    require(imports.get(call(r,0x150))=="_memcpy","bulk move is not bound to libc memcpy")
    r.fixed(0x154,[0xaa1503e1,0x1400001d])
    r.fixed(0x1cc,[0xab130021,0x54000362,0x52800020,*restore])
    return len(r.seen)


class Caller(State):
    def __init__(self,module,name,layout,flag,room,empty,ok,utf,failed,compact):
        super().__init__(name,layout,False,ok,0,0,0,0,0)
        self.encoder=module=="encoder"
        self.read_string=name=="read_string"
        self.string=name in ("read_string","write_string")
        self.tagged=name in ("put_tagged","write_option","write_result")
        self.flag,self.room,self.empty,self.utf=flag,room,empty,utf
        self.failed,self.compact=failed,compact
        self.sizes.update({"srcDesc":16,"state":40,"out":24})
        self.init("srcDesc",bytes_of("src",8)+bytes_of("size",8))
        self.original=(bytes_of(layout,8)+bytes_of("alignment",8)+bytes_of("pos",8)
                       +[failed,compact]+[("pad",i) for i in range(6)]+bytes_of("open",8))
        self.init("state",self.original)
        self.events=[]
        if self.encoder:
            self.x.update({0:Ptr("state"),1:Ptr("desc"),2:flag if self.tagged else Ptr("srcDesc"),3:Ptr("srcDesc")})
        elif not self.read_string:
            self.x[2]=layout
            self.x[3]=flag if self.tagged else Ptr("srcDesc")
            if self.tagged:
                self.x[4]=Ptr("srcDesc")

    def order(self,a,b):
        if (a,b)==("pos","len"):
            return self.room # -1,0,1
        if (a,b)==("size",0):
            return int(not self.empty)
        return super().order(a,b)

    def add(self,a,imm):
        if a=="pos":
            require(self.room<0 and imm==1,"unsafe tagged cursor advance")
            return "afterTag"
        return super().add(a,imm)

    def store(self,p,bs):
        if isinstance(p,Ptr) and p.area=="state":
            require(self.encoder and (p.off,len(bs)) in ((16,8),(24,1),(25,1)),"unexpected writer mutation")
            self.range(p,len(bs))
            for i,b in enumerate(bs):
                self.mem[p.area,p.off+i]=b
            return
        super().store(p,bs)

    def extra(self,w):
        d,n,m=w&31,w>>5&31,w>>16&31
        if w & 0xfffffc1f==0xf2401c1f:  # TST Xn,#255; consumed by B.EQ
            require(self.x[n] in (0,1),"unclassified option tag")
            self.cmp=self.x[n]
        elif w&0xffe0fc00==0x38206800:
            require((self.x[n],self.x[m])==("base","pos") and self.room<0,"tag store outside destination")
            self.events.append(("tag",self.x[d]))
        elif w&0xffe0fc1f==0xfa400002:  # CCMP Xn,Xm,#2,EQ
            require((w>>12&15)==0,"wrong CCMP predicate")
            self.cmp=self.order(self.x[n],self.x[m]) if self.cc(0) else 1
        else:
            return False
        return True

    def branch_link(self,address,targets):
        self.count+=1
        x=self.x
        if address==targets["utf"]:
            if self.read_string:
                require(self.read(x[0],16)==self.read(Ptr("desc"),16) and
                        (x[1],x[2])==("fieldStart","fieldEnd"),"validating wrong output span")
            else:
                require(self.read(x[0],16)==self.read(Ptr("srcDesc"),16) and
                        (x[1],x[2])==(0,"size"),"validating wrong string input")
            self.events.append("utf")
            ret={0:self.utf}
        elif address==targets["get"] and self.read_string:
            require(self.read(x[0],16)==self.read(Ptr("desc"),16) and
                    (x[1],x[2],x[3])==("pos","end",self.layout!=0),"reading wrong string field")
            self.store(x[8],option("fieldStart","fieldEnd") if self.ok else [0]+[("unknown",i) for i in range(1,24)])
            self.events.append("span")
            ret={}
        else:
            require(address==targets["put"] and not self.read_string,"unknown call")
            start="afterTag" if self.tagged else "pos"
            mode=(self.layout==2) if self.kind=="write_bytes" else self.layout!=0
            require(self.read(x[0],16)==self.read(Ptr("desc"),16) and
                    self.read(x[3],16)==self.read(Ptr("srcDesc"),16) and
                    (x[1],x[2])==(start,mode),"wrong put_span inputs")
            self.events.append("span")
            ret={0:self.ok,1:"final" if self.ok else 0}
        self.x={i:v for i,v in x.items() if 19<=i<=29 or i==31}
        self.x.update(ret)
        self.x[30]="continuation"
        self.cmp=None
        self.q={}

    def verify(self):
        events=[]
        if self.read_string:
            events=["span"]+(["utf"] if self.ok else [])
            ok=self.ok and self.utf
            expected=option("fieldStart","fieldEnd") if ok else [0]*24
            require(self.read(Ptr("out"),24)==expected,"invalid string result")
        else:
            runs=not self.encoder or not self.failed
            absent=self.kind=="write_option" and not self.flag
            if self.kind=="write_string" and runs:
                events.append("utf")
            delegate=runs and (not self.tagged or self.room<0) and not absent and (not self.string or self.utf)
            if delegate:
                events.append("span")
            ok=delegate and self.ok or (absent and runs and self.empty and self.room<0)
            if self.tagged and ok:
                events.append(("tag",self.flag))
            cursor="afterTag" if absent else "final"
            if self.encoder:
                state=self.original.copy()
                if ok:
                    state[16:24]=bytes_of(cursor,8)
                    if self.layout==1 and not absent and self.kind!="write_bytes":
                        state[25]=1
                elif runs:
                    state[24]=1
                require(self.x[0]==0 and self.read(Ptr("state"),40)==state,"bad encoder state")
            else:
                require((self.x[0],self.x[1])==(int(bool(ok)),cursor if ok else 0),"bad writer result")
        require(self.events==events,"callee or tag-write order differs from source")
        return int(bool(ok))+2*int("span" in events)+4*int("utf" in events)+8*int(any(isinstance(e,tuple) for e in events))


def bind(core):
    payload=("put_prefix","copy_bytes","put_span","write_field","write_bytes","write_string","read_string",
             "get_span","put_tagged","write_result","write_option")
    fns=[f for f in core["fns"] if f["name"]["module"]=="payload" and f["name"]["name"] in payload]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                            ("Span","Layout","Option") for k in ("Struct","Enum"))]
    require(binding_digest(core, [fns, types]) == "0fb702c12346b99da4880b4f1e9121946b520bbae49b2629b0001fbbc103c3b5",
            "Core span or tagged operations changed")
    enc=[f for f in core["fns"] if f["name"]["module"]=="encoder" and f["name"]["name"] in ("write_result","write_option","write_field","write_bytes","write_string")]
    require(binding_digest(core, enc) == "5b446ba204520c675531a6b98cfa98d5ca749be1c9504dda328dcffb90e7d944",
            "Core encoder span writes changed")
    return {(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}


def run(img,core,out):
    ids=bind(core)
    entries=img.core_entries(core)
    def routine(mod,name): return Routine(*entries[ids[mod,name]])
    span=routine("payload","put_span")
    imports,_=linkage(img)
    res={"payload::put_span":put_span(span,routine("payload","put_prefix").base,imports)}
    res.update(wrappers(routine,out))
    return res


def checked_case(mod,name,args,r,targets):
    s=Caller(mod,name,*args)
    s.exec(r,targets)
    return s.verify()


def wrappers(routine,out,check_case=checked_case,read_target="get_span"):
    targets={"put":routine("payload","put_span").base,"get":routine("payload",read_target).base,
             "utf":routine("simdutf8","valid_utf8").base}
    res={}
    k=0
    kernels=[]
    for mod,ns in [("payload",["write_field","write_bytes","write_string","read_string","put_tagged","write_option",
                                "write_result"]),("encoder",["write_option","write_result","write_field","write_bytes","write_string"])]:
        for name in ns:
            r=routine(mod,name)
            tag=name in ("put_tagged","write_option","write_result")
            enc=mod=="encoder"
            axes=(range(3),range(2 if tag else 1),(-1,0,1) if tag else (0,),
                  range(2 if name=="write_option" else 1),range(2),
                  range(2 if name in ("write_string","read_string") else 1),range(2 if enc else 1),
                  range(2 if enc else 1))
            states=[]
            for args in product(*axes):
                states.append(check_case(mod,name,args,r,targets))
            require(len(r.seen)==len(r.words),"uninterpreted span wrapper")
            res[mod+"::"+name]=len(r.seen)
            labels=("l","tag","room","empty","ok","utf","failed","compact")
            args=" ".join(f"({label} : Fin {len(axis)})" for label,axis in zip(labels,axes))
            index="l.val"
            for lab,axis in zip(labels[1:],axes[1:]):
                index=f"({index}*{len(axis)}+{lab}.val)"
            kernels.append(f"""def records{k} : Array Nat := #{states}
theorem cases{k} : ∀ {args}, records{k}[{index}]! =
    spec {k} (tag.val==1) (room.val==0) (empty.val==1) (ok.val==1) (utf.val==1) (failed.val==1) := by decide +kernel
""")
            k+=1
    prove(out,kernels)
    return res


def prove(out,kernels):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    substrate=HERE/"TextCopy.lean"
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(HERE),"-o",str(out/"TextCopy.olean"),
                    str(substrate)],cwd=formal,env=env,check=True)
    source=out/"SpanCallCandidate.lean"
    source.write_text((HERE/"SpanCalls.lean.inc").read_text()+"\n"+"\n".join(kernels))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(source.with_suffix(".olean")),
                    str(source)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","SpanCallCandidate"],cwd=formal,env=env,check=True)


def check_mutations(path, core):
    """Replay the original symbolic checkers on Makoto's private caller images."""
    import tempfile
    from arrays import ArrayCaller, read_paths, write_paths
    from encoder_calls import trace
    from field_marks import Marker, patch, reservation
    from macho import Image
    from tagged_read import Tagged

    image = Image(path)
    imports, _ = linkage(image)
    original = image.core_entries(core)
    count = 0

    def replay(routine, case):
        module, name = case["key"].split("::")
        worker, target = case["check"], case["target"]
        if worker == "reservation":
            return reservation(routine, module == "encoder")
        if worker == "patch":
            return patch(routine, target, imports)
        if worker == "write_paths":
            return write_paths(routine)
        if worker == "read_paths":
            return read_paths(routine)
        if worker == "put_span":
            return put_span(routine, target, imports)
        if worker == "encoder":
            for args in case["args"]:
                trace(routine, name, target, *args)
            return
        constructor, prefix = {
            "marker": (Marker, (name,)),
            "array": (ArrayCaller, (module, name)),
            "collection": (State, (name,)),
            "tagged": (Tagged, (name,)),
            "caller": (Caller, (module, name)),
        }[worker]
        for args in case["args"]:
            state = constructor(*prefix, *args)
            state.exec(routine, target)
            state.verify()

    with tempfile.TemporaryDirectory(prefix="norito-caller-mut-") as temporary:
        candidate = Path(temporary) / "candidate.dylib"
        for case, data in image.controls("callers", image.entry_metadata(core)):
            slot = case["id"]
            name = case["key"].split("::")[1]
            # A worker that does not recognize the original instruction sequence
            # provides no evidence that the edit caused the rejection.
            try:
                replay(Routine(*original[slot]), case)
            except (ValueError, KeyError) as error:
                raise ValueError(f"unsupported original {case['key']}: {error}") from error
            candidate.write_bytes(data)
            changed = Image(candidate).core_entries(core)[slot]
            require(changed != original[slot], "unchanged caller")
            try:
                replay(Routine(*changed), case)
            except (ValueError, KeyError):
                print("Rejected", name, case["label"])
                count += 1
            else:
                raise AssertionError(f"accepted {name} {case['label']}")
    require(count == 50, "incomplete caller controls")
    return count


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true", required=True)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("core", type=Path)
    args = parser.parse_args()
    print(f"{check_mutations(args.artifact, json.loads(args.core.read_bytes()))} mutations rejected.")
