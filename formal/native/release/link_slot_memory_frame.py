"""Verify byte isolation for the actual frame writer's payload copy and header/checksum callees."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms, boolean
from flow import words
from frame_kernel import audit_module, verify
from frame_write import PathProof, Sample, bind, generate
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, lit
from release.link_slot_memory import proposed_kind
from release.link_slot_memory_header import MODEL, definition
from release.link_slot_memory_header_result import ANY_ORDER


class WriterWindows(PathProof):
    def __init__(self,*args):
        super().__init__(*args)
        self.windows=[]

    def summarize_block(self,symbol,pc,code):
        self.store_pc=self.image.address(symbol)+4*pc
        return super().summarize_block(symbol,pc,code)

    def call(self,dest):
        if dest==self.ids['write_header'] or dest==self.ids['write_word']:
            desc=self.reg[0]
            require(isinstance(desc,Stack),'missing private output descriptor')
            base=self.access(desc,8)
            if dest==self.ids['write_header']:
                ptr,width=base,self.reg[3]
                name='frame::write_header'
            else:
                ptr,width=self.op(base,'+',self.reg[1]),lit(8)
                name='frame::write_word'
        else:
            require(dest==self.ids['crc'],'wrong frame-copy callee')
            ptr,width=self.reg[0],self.reg[2]
            name='crc64_xz_copy'
        self.windows.append((self.store_pc,name,ptr.term,width.term))
        super().call(dest)


CHECK_ACTIVE = """
def enabled (pairs : List (Bool × Window)) : List Window :=
  pairs.filterMap fun r => if r.1 then some r.2 else none

theorem enabledFits {out cap rows} (h : rows.all (fun r : Bool × Window => !r.1 || fits out cap r.2) = true) :
    (enabled rows).all (fits out cap) = true := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨on,w⟩ := hd
    cases on <;> simp_all [enabled]
"""


def run(image,corepath,out):
    out=out.resolve()
    raw=corepath.read_bytes()
    funcs,ids=bind(image,json.loads(raw))
    symbol=funcs['write_frame']
    start,body=image.symbol(symbol)
    terms=Terms()
    cover,good=boolean(False),boolean(True)
    seen,paths,events=set(),set(),set()
    # The same source partition used by frame_write.generate, checked against it below.
    cases=[Sample(),Sample(length=40),Sample(length=0),Sample(length=120),Sample(cap=20),
           Sample(length=125829120,cap=134217728,src=134217728),Sample(schema=9),
           Sample(src=3),Sample(length=80,src=100),Sample(align=3),Sample(align=3,length=100000000)]
    for case in cases:
        path=WriterWindows(image,ids,terms,'write_frame',case)
        selected,holds=path.result(symbol)
        cover=terms.either(cover,selected)
        good=terms.both(good,terms.either(terms.no(selected),holds))
        seen.update(path.seen)
        paths.add(selected)
        events.update((pc,name,selected,addr,width) for pc,name,addr,width in path.windows)
    domain=path.conjunction(v.term for v in path.domain)
    facts=terms.both(cover,good)
    _,ordinary_words,ordinary_paths=generate(image,symbol,ids,'write_frame')
    require((len(seen),len(paths))==(ordinary_words,ordinary_paths),'ordinary frame path partition changed')
    static={start+4*i for i,w in enumerate(words(body)) if proposed_kind(w)=='indirect'}
    reached={image.address(sym)+4*i for sym,i in seen}
    require(not (static & reached),'source-valid frame writer reached an unmodelled public data store')
    span='['+','.join(f'({s.name},({a.name},{w.name}))' for _,_,s,a,w in
                      sorted(events,key=lambda x:(x[0],x[2].name,x[3].name,x[4].name)))+']'
    name='FrameWriterSlot'
    args=' '.join(terms.vars)
    binders=terms.binders()
    src=[f'namespace {name}',MODEL,ANY_ORDER,CHECK_ACTIVE,definition(path,'domain',domain.name,'Bool'),
         definition(path,'paths',facts.name,'Bool'),definition(path,'windows',span,'List (Bool × Window)'),
         f'''theorem checked {binders} (valid : domain {args} = true) :
    paths {args} = true ∧ (windows {args}).all (fun r => !r.1 || fits out cap r.2) = true := by
  unfold domain at valid
  unfold paths windows fits
  simp only [List.all_cons,List.all_nil]
  bv_decide (config := {{binaryProofs := false, trimProofs := false, timeout := 300}})

theorem savedBytes {binders} (top : Addr)
    (valid : domain {args} = true) (loan : out+cap ≤ top-8 ∨ top ≤ out)
    (a b : Mem) (trace : Uses (enabled (windows {args})) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outsideAny trace (enabledFits (checked {args} valid).2)
  rcases loan with l|r
  · exact Or.inr (Nat.le_trans l lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi r)
end {name}
open Lean in
run_cmd do
  let allowed ← collectAxioms `{name}.checked
  for dep in ← collectAxioms `{name}.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected frame writer composition dependency"''']
    module='FrameWriterSlotCandidate'
    audit_module(out,'SliceDistance')
    verify(out,module,name+'.checked','\n'.join(src)+'\n',namespace_audit=True)
    report=dict(image_sha256=sha(image.data),core_sha256=sha(raw),start=start,reachable_words=len(seen),symbolic_paths=len(paths),
                indirect_store_pcs=sorted(static),source_unreachable_stores=sorted(static-reached),callee_windows=sorted({(p,n) for p,n,*_ in events}),
                source_sha256=sha((out/(module+'.lean')).read_bytes()), lrat_sha256=sha((out/'refutation.lrat').read_bytes()))
    write_json(out/'link-slot-frame-writer.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        parser.add_argument(key,type=Path)
    arg=parser.parse_args()
    report=run(Image(arg.image),arg.core,arg.out)
    print(report['reachable_words'],report['symbolic_paths'],len(report['indirect_store_pcs']))
