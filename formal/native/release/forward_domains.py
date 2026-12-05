"""Recheck public writer handoffs against the linked ABI and the original buffer loans."""
import argparse
import json
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import arrays
import field_marks
import span_calls
from collection_calls import Ptr
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from release.checksum_domains import lean
from release.container_domains import TracePC
from text_object import SIZE as TEXT_SIZE
from utf8 import Routine


class SingleValue(span_calls.Caller):
    """Encoder forwarding a validated Text object or two u64 halves."""
    def branch_link(self, address, target):
        require(address == target and not self.events, "incorrect text or wide target")
        require(self.x[1] == "pos", "incorrect scalar forwarding cursor")
        if self.kind == "write_text":
            require((self.x[2],self.x[3]) == (self.layout,Ptr("text")), "wrong text loan or layout")
        else:
            require((self.x[2],self.x[3]) == ("low","high"), "incorrect wide-word forwarding")
        self.events.append("forward")
        self.x = {i:v for i,v in self.x.items() if 19 <= i <= 29 or i == 31}
        self.x.update({0:self.ok,1:"final" if self.ok else 0,30:"continuation"})
        self.cmp = None
        self.q = {}

    def verify(self):
        require(self.events == ([] if self.failed else ["forward"]), "missing or extraneous delegation")


class Handoffs:
    def __init__(self, image, core):
        span_calls.bind(core)
        arrays.bind(core)
        field_marks.bind(core)
        ents = image.core_entries(core)
        self.entries = {core["fns"][i]["name"]["module"]+"::"+core["fns"][i]["name"]["name"]:e for i,e in ents.items()}
        self.names = {addr:n for n,(addr,_) in self.entries.items()}
        self.observed = {}

    def execute(self, caller, state, routine, targets):
        tracked = TracePC(routine)
        original = state.branch_link
        def call(dest, expected):
            site = tracked.base + tracked.pc
            callee = self.names[dest]
            require(state.frame > 0 and state.frame % 16 == 0, "unaligned writer call stack")
            kind = callee.split("::")[1]
            descriptors = {0:"desc"}
            if kind in {"put_span","write_array"}:
                descriptors[3] = "srcDesc"
            if kind == "seal_frame":
                descriptors[1] = "schemaDesc"
            if kind == "valid_utf8":
                descriptors = {0:"srcDesc"}
            slots = []
            for reg, origin in descriptors.items():
                desc = state.x[reg]
                require(isinstance(desc,Ptr) and desc.area in {origin,"stack"}, "wrong descriptor origin")
                require(state.read(desc,16) == state.read(Ptr(origin),16), "changed borrowed data address or extent")
                off = desc.off+state.frame if desc.area=="stack" else None
                if off is not None:
                    require(off%8 == 0 and 0 <= off <= state.frame-16, "misplaced private descriptor")
                else:
                    require(desc.off == 0, "shifted incoming descriptor")
                slots.append(dict(register=reg,source=origin,private_offset=off))
            private = [s["private_offset"] for s in slots if s["private_offset"] is not None]
            if len(private) == 2:
                require(abs(private[0]-private[1]) >= 16, "overlapping private descriptors")
            tagged = kind=="put_span" and state.tagged
            if tagged:
                require(state.x[1]=="afterTag" and state.room < 0, "unchecked tag increment")
            if kind=="put_span":
                require(state.x[2] in (0,1) and all(e=="utf" for e in state.events), "noncanonical mode or prior output write")
            if kind=="valid_utf8":
                require((state.x[1],state.x[2])==(0,"size"), "unchecked string input subspan")
            if callee=="text::write":
                require(state.x[3] == Ptr("text"), "changed Text object loan")
            observed=dict(caller=caller,callee=callee,pc=site,target=dest,frame_bytes=state.frame,
                          descriptors=slots,tagged_cursor=tagged)
            if callee=="text::write":
                observed["immutable_text_bytes"]=TEXT_SIZE
            original(dest, expected)  # also checks path-specific full ABI, including layout and bool
            require(self.observed.setdefault(site,observed)==observed, "ambiguous writer loan provenance")
        state.branch_link=call
        try:
            state.exec(tracked,targets)
            result=state.verify()
        finally:
            del state.branch_link
        return result

    def scan(self):
        selected = []
        for mod,names in [("encoder", ["write_field","write_bytes","write_string","write_option","write_result",
                                       "write_array","write_text","write_wide","finish_field","seal"]),
                          ("payload", ["write_field","write_bytes","write_string","write_option","write_result","put_tagged"])]:
            for name in names:
                caller = mod+"::"+name
                start,body=self.entries[caller]
                routine=Routine(start,body)
                if name in {"seal","finish_field"}:
                    callee = "frame::seal_frame" if name == "seal" else "payload::finish_field"
                    target=self.entries[callee][0]
                    for args in product(range(3),range(2),range(2),range(2),range(2)):
                        self.execute(caller,field_marks.Marker(name,*args),routine,target)
                elif name in {"write_array","write_text","write_wide"}:
                    target=self.entries[{"write_text":"text::write"}.get(name,"payload::"+name)][0]
                    for layout,empty,ok,failed,mark in product(range(3),range(2),range(2),range(2),range(2)):
                        cls=arrays.ArrayCaller if name=="write_array" else SingleValue
                        state=cls("encoder",name,layout,0,0,empty,ok,0,failed,mark)
                        if name=="write_wide":
                            state.x.update({2:"low",3:"high"})
                        elif name=="write_text":
                            state.x[2]=Ptr("text")
                        self.execute(caller,state,routine,target)
                else:
                    ts={k:self.entries[n][0] for k,n in (("put","payload::put_span"),("get","payload::get_prefix"),("utf","simdutf8::valid_utf8"))}
                    tag=name in {"put_tagged","write_option","write_result"}
                    axes=(range(3),range(2 if tag else 1),(-1,0,1) if tag else (0,),
                          range(2 if name=="write_option" else 1),range(2),range(2 if name=="write_string" else 1),
                          range(2 if mod=="encoder" else 1),range(2 if mod=="encoder" else 1))
                    for args in product(*axes):
                        self.execute(caller,span_calls.Caller(mod,name,*args),routine,ts)
                require(len(routine.seen)==len(routine.words), "uncovered writer instruction in "+caller)
                for j,w in enumerate(routine.words):
                    if w>>26 in (5,37):
                        pc=start+4*j
                        dest=pc+4*signed(w%2**26,26)
                        if w>>26==5 and start<=dest<start+len(body):
                            continue
                        require(dest in self.names and pc in self.observed and self.observed[pc]["target"]==dest,
                                "uncovered writer transfer")
                        selected.append(pc)
        require(set(selected)==self.observed.keys(), "unknown observed transfer")
        return [self.observed[pc] for pc in sorted(selected)]


def run(imagefile,corefile,out,previous=None):
    im=Image(imagefile)
    core=json.loads(corefile.read_bytes())
    calls=Handoffs(im,core)
    sites=calls.scan()
    src=[Path(__file__).with_name("forward_domains.lean.inc").read_text()]
    for i,r in enumerate(sites):
        start,body=calls.entries[r["caller"]]
        pc,depth=r["pc"],r["frame_bytes"]
        idx=(pc-start)//4
        off=(r["target"]-pc)//4 % 2**26
        src.extend([f"private def code{i} : Array Nat := #{list(words(body))}",
                    f"example : code{i}[{idx}]! = 37*2^26+{off} := by decide +kernel"])
        for s in r["descriptors"]:
            n=s["private_offset"]
            if n is not None:
                src.extend([f"example (sp : Nat) (out inp : Range) (stack : {depth} < sp ∧ sp < 2^64 ∧ sp % 16 = 0)",
                            f"    (loans : apart ⟨sp-{depth},{depth}⟩ out ∧ apart ⟨sp-{depth},{depth}⟩ inp) :",
                            f"    let d : Range := ⟨sp-{depth}+{n},16⟩",
                            "    nonwrap d ∧ d.base % 8 = 0 ∧ apart d out ∧ apart d inp :=",
                            f"  privateDescriptor sp {depth} {n} out inp stack (by decide) loans"])
        if r["callee"] == "simdutf8::valid_utf8":
            src.extend(["example (src : Range) (valid : nonwrap src) :",
                        "    0 ≤ src.size ∧ finish src < 2^64 ∧ (∀ j, j < src.size → src.base+j < finish src) :=",
                        "  fullRead src valid"])
        if r["callee"]=="payload::put_span":
            b=str(r["tagged_cursor"]).lower()
            src.extend([f"example (pos : Nat) (o : Range) (valid : pos < 2^64 ∧ nonwrap o) (guard : {b} = true → pos < o.size) :",
                        f"    (if {b} then (pos+1)%2^64 else pos) = (if {b} then pos+1 else pos) ∧",
                        f"    ({b} = true → pos+1 ≤ o.size ∧ pos+1 < 2^64) := cursor {b} pos o valid guard"])
    lean(out.resolve(),"ForwardDomains","\n".join(src)+"\n")
    report=dict(image_sha256=sha(im.data),core_sha256=sha(corefile.read_bytes()),sites=sites,
                assumptions=["valid caller-owned initialized buffers and typed ABI values",
                             "exclusive writable output and Writer disjoint from all readable loans",
                             "aligned incoming descriptors and private nonwrapping disjoint stack"])
    if previous is not None:
        require(json.loads(previous.read_bytes())==report,"stale writer argument-domain evidence")
    write_json(out/"domains.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for option in ("image","core","out"):
        p.add_argument("--"+option,required=True,type=Path)
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    print("Verified writer call domains:",len(run(a.image,a.core,a.out,a.replay)["sites"]))
