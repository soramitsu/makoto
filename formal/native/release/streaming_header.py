"""Validate the signed bounded streaming header reader, its default wrapper and native word reads."""

import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms, boolean
from flow import PIN, words
from core_binding import verify_frame as prove_sat
from frame_read import Reader, Sample
from macho import Image,require
from norito import sha,write_json
from prepared_frame import Word,lit


class Bounded(Reader):
    """Read the same two descriptors and bind both u64 fields to eight actual wire bytes."""
    nested_symbols=()

    def __init__(self,image,ids,terms,sample,maximum):
        super().__init__(image,ids,terms,"inspect_header",sample)
        self.maximum=Word(terms.var("maximum",64),maximum)
        self.reg[2]=self.maximum
        for start,value in [(23,sample.size),(31,sample.crc)]:
            for j in range(8):
                self.bytes[start+j]=Word(terms.var(f"wire{start+j}",8),value>>(8*j)&255)
        def field(start):
            value=lit(0)
            for j in range(8):
                cell=self.resize(self.bytes[start+j],64)
                value=self.op(value,"|||",self.op(cell,"<<<",lit(8*j))) if j else cell
            return value
        self.size,self.crc=field(23),field(31)
        def byte(i,b):
            return self.op(self.resize(self.bytes[i],64),"==",lit(b))
        magic=dict(enumerate(b"NRT0\0"))
        good=[self.op(self.cap,">=",lit(40)),self.op(self.schema_len,"==",lit(16))]
        good += [byte(i,b) for i,b in {**magic,22:0}.items()]
        flags=self.op(byte(39,0),"||",byte(39,2))
        good.append(self.op(self.op(byte(5,0),"&&",flags),"||",self.op(byte(5,1),"&&",byte(39,0))))
        good.extend(self.op(self.bytes[6+i],"==",self.schema_bytes[i]) for i in range(16))
        good.append(self.op(self.size,"<=",self.maximum))
        self.ok=good[0]
        for condition in good[1:]:
            self.ok=self.op(self.ok,"&&",condition)
        self.calls=[]

    def op(self,a,k,b):
        if k=="<<<":
            return Word(self.terms.op(a.term,k,b.term),a.sample<<b.sample & ((1<<a.term.width)-1))
        return super().op(a,k,b)

    def summarize_block(self,symbol,pc,code):
        self.at_word=pc
        return super().summarize_block(symbol,pc,code)

    def call(self,dest):
        require(dest==self.ids["read_word"],"unexpected bounded-header callee")
        self.calls.append((self.at_word,self.reg[1].sample))
        return super().call(dest)


def binding(image,core):
    names=("inspect_header","inspect_header_bounded","read_word")
    rows=[f for f in core["fns"] if f["name"]["module"]=="frame" and f["name"]["name"] in names]
    layouts=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
             ("Layout","Option","Header") for k in ("Struct","Enum"))]
    digest=sha(json.dumps([rows,layouts],sort_keys=True,separators=(",",":")).encode())
    require(digest=="8f5ca0a4cc74bd17ce9dabc3b9a0bdda014726fbcc1a3dcb47ac20675f4c81a9",
            "review signed bounded-header contract or data layout")
    entries=image.core_entries(core)
    selected={f["name"]["name"]:(i,*entries[i]) for i,f in enumerate(core["fns"]) if f in rows}
    require(set(selected)==set(names),"missing header entries")
    return selected,digest


def bounded_cases():
    base_sample=Sample(size=3)
    cases=[(base_sample,3),(base_sample,2),(replace(base_sample,size=0),0),
           (replace(base_sample,size=2**64-1),2**64-1),(replace(base_sample,cap=39),3),
           (replace(base_sample,schema_len=8),3)]
    cases.extend((replace(base_sample,bad=i),3) for i in (0,1,2,3,4,22))
    cases.extend((replace(base_sample,mismatch=i),3) for i in range(16))
    cases.extend((replace(base_sample,minor=m,flags=f),3) for m,f in [(0,1),(0,2),(1,0),(1,2),(2,0)])
    return cases


def encode(image,entries):
    terms=Terms(); seen=set(); paths=set(); calls=set()
    cover,claims=boolean(False),boolean(True)
    ids={k:v[1] for k,v in entries.items()}
    i,base,code=entries["inspect_header_bounded"]
    symbol=f"_mk_fn{i}"
    for sample,maximum in bounded_cases():
        trace=Bounded(image,ids,terms,sample,maximum)
        pred,holds,domain=trace.result(symbol)
        paths.add(pred);seen.update(trace.seen);calls.update(trace.calls)
        cover=terms.either(cover,pred)
        claims=terms.both(claims,terms.either(terms.no(pred),holds))
    require(seen=={(symbol,j) for j in range(len(code)//4)} and {n for _,n in calls}=={23,31},
            "incomplete bounded reader coverage")
    conclusion=terms.either(terms.no(domain),terms.both(cover,claims))
    # The inherited default reader allocated address expressions for its own
    # specification. Only the decoded transfers and the new wire predicate are live.
    live={conclusion.name}; retained=[]
    for t,e in reversed(terms.lines):
        if t.name in live:
            retained.append((t,e));live.update(re.findall(r"\bv\d+\b",e))
    terms.lines=retained[::-1]
    text=terms.theorem("streamedHeaderRefines",conclusion,
                       "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})")
    return text,len(paths),len(seen),[(base+4*k,n) for k,n in sorted(calls)]


def equality_control(image,entries,pc):
    fid,base,body=entries["inspect_header_bounded"]
    ix=(pc-base)//4
    original=words(body)[ix]
    require(original%16==9,"expected B.LS inclusive maximum check")
    bad=(original & ~15)|3
    changed=bytearray(body)
    struct.pack_into("<I",changed,ix*4,bad)
    symbol=f"_mk_fn{fid}"
    class Mutant:
        def symbol(self,key):
            require(key==symbol,"unrelated header mutation target")
            return base,bytes(changed)
    ids={k:v[1] for k,v in entries.items()}
    tags=[]
    for candidate in (image,Mutant()):
        trace=Bounded(candidate,ids,Terms(),Sample(size=3),3)
        trace.trace(symbol)
        tags.append(trace.result_bytes[0].sample)
    require(tags==[1,0],"equality mutation did not change the native return tag")
    return {"pc":pc,"word":original,"replacement":bad,"size":3,"maximum":3,"returned_tags":tags}


def run(image,core,out,bounds):
    out=Path(out).resolve();out.mkdir(exist_ok=True,parents=True)
    bounds=Path(bounds).resolve()
    entries,bound=binding(image,core)
    text,paths,coverage,calls=encode(image,entries)
    sat=out/"refinement"
    prove_sat(sat,"StreamHeaderFields","streamedHeaderRefines",text)
    _,default,wrapper=entries["inspect_header"];_,start,body=entries["inspect_header_bounded"]
    _,helper,load=entries["read_word"]
    ranks=json.loads((bounds/"bounds.json").read_bytes())
    require(ranks["image_sha256"]==sha(image.data),"mixed linked progress candidate")
    by_entry=ranks["transitive"]["entry_bounds"]
    rows={n:by_entry["frame::"+n] for n in entries}
    require(ranks["transitive"]["source_sha256"]==sha((bounds/"Transitive.lean").read_bytes()),
            "changed linked transitive ranks")
    wrapper_words=words(wrapper); raw=words(body); read=words(load)
    ops=HERE/"streaming_header.lean.inc"
    intro=["import Transitive","import Lean","set_option maxRecDepth 65536","set_option maxHeartbeats 0",
           "namespace Norito.Release.StreamingHeader", "open Norito.Native.Flow",
           f"def wrapper : Array Nat := #{wrapper_words}",f"def header : Array Nat := #{raw}",
           f"def readWordCode : Array Nat := #{read}",ops.read_text(),
           f"theorem wrapperBinds : defaultTarget {default} wrapper = some ({start},67108864) := by decide +kernel",
           f"theorem sitesBind : wordSite header {start} {(calls[0][0]-start)//4} 23 = some {helper} ∧",
           f"    wordSite header {start} {(calls[1][0]-start)//4} 31 = some {helper} := by decide +kernel",
           f"theorem savedMaximum : header[{(calls[0][0]-start)//4-1}]? = some 0xaa0203f4 := by decide +kernel",
           f"theorem guardBinds : maxBranch header {start} {(calls[0][0]-start)//4+1} = some ({calls[0][0]+12},{calls[1][0]-12}) := by decide +kernel",
           f"theorem fastReadBinds : fastReader readWordCode {helper} = true := by decide +kernel"]
    for n,(fid,pc,_) in entries.items():
        intro += [f"theorem finishes{fid} (picks : Nat → Nat → Bool) :",
                  f"    Norito.Release.Bounds.runs (Norito.Release.Bounds.program env false imageTable) picks {rows[n]} [{pc}] = true :=",
                  f"  entryFinishes {pc} {rows[n]} (by decide +kernel) picks"]
    ix=(calls[0][0]-start)//4+2
    old=raw[ix]; bad=(old & ~15)|3
    require(old%16==9,"bounded reader did not use unsigned B.LS")
    control=equality_control(image,entries,start+4*ix)
    intro += [f"def mutant := header.set! {ix} {bad}",
              f"theorem mutationDenied : maxBranch mutant {start} {ix-1} = none ∧",
              f"    admitsColumn ({old}%16) 3 3 = true ∧ admitsColumn ({bad}%16) 3 3 = false := by decide +kernel",
              "end Norito.Release.StreamingHeader"]
    source="\n".join(intro)+"\n"
    name="StreamingHeader"; file=out/(name+".lean");file.write_text(source)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(out,bounds))))
    subprocess.run(["lean","-DwarningAsError=true","-R",out,"-o",file.with_suffix(".olean"),file],cwd=PIN,env=env,check=True)
    subprocess.run(["leanchecker",name],cwd=PIN,env=env,check=True)
    result=dict(image_sha256=sha(image.data),core_binding_sha256=bound,source_sha256=sha(source.encode()),
                functional_obligation_sha256=sha((sat/"StreamHeaderFields.lean").read_bytes()),cnf_sha256=sha((sat/"problem.cnf").read_bytes()),
                lrat_sha256=sha((sat/"refutation.lrat").read_bytes()),entries={n:dict(entry=v[1],bound=rows[n]) for n,v in entries.items()},
                input_limit="arbitrary u64 inclusive maximum",wrapper_limit=67108864,reachable_header_words=coverage,
                symbolic_path_guards=paths,helper_calls=calls,header_bytes=40,mutation=control,
                domain="two valid initialized slice descriptors, readable immutable input/schema spans and disjoint aligned 32-byte indirect Option<Header> result, valid private stack",
                claim="all 32 ABI result bytes, exact typed fields and wire acceptance, including arbitrary size/checksum octets, malformed inputs and inclusive bound")
    write_json(out/"streaming-header.json",result)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out","bounds"):
        p.add_argument(k,type=Path)
    a=p.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.bounds))
