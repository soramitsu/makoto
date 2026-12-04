"""Prove each indexed tag write of the payload and encoder option/result routines stays in its output loan."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from span_calls import Caller, bind
from utf8 import Routine


class AtInstruction(Routine):
    def get(self, offset):
        self.pc = self.base+offset
        return super().get(offset)


class WriteTrace(Caller):
    def __init__(self, routine, module, name, args):
        super().__init__(module,name,*args)
        self.routine = routine
        self.indexed = []

    def extra(self, w):
        if w & 0xffe0fc00 == 0x38206800:
            base, index = w >> 5 & 31, w >> 16 & 31
            require((self.x[base],self.x[index]) == ('base','pos'), 'tag store lost output pointer or cursor')
            self.indexed.append((self.routine.pc,w,base,index))
        return super().extra(w)


MODEL = """
open Norito.Release.LinkSlotMemory
structure Indexed where
  pc : Nat
  word : Nat
  base : Nat
  idx : Nat
  deriving Inhabited, DecidableEq

def storeOK (code : List (Nat × Nat)) (s : Indexed) : Bool :=
  code.contains (s.pc,s.word) && s.word &&& 0xffe0fc00 == 0x38206800 &&
  decodeWrite s.word == some (.indexed s.base s.idx 1)

def roomClass (cursor capacity : Nat) : Nat :=
  if cursor < capacity then 0 else if cursor == capacity then 1 else 2

theorem room {pos cap : Nat} (classed : roomClass pos cap = 0) : pos < cap := by
  unfold roomClass at classed
  split at classed <;> first | assumption | (split at classed <;> contradiction)

theorem addressIntact {ptr pos cap top : Nat} (fits : pos < cap) (mapped : ptr+cap < 2^64)
    (regs : Nat → BitVec 64) (s : Indexed) (base : regs s.base = BitVec.ofNat 64 ptr)
    (cursor : regs s.idx = BitVec.ofNat 64 pos) (a b : Nat → UInt8)
    (write : ∀ p, p ≠ (regs s.base+regs s.idx).toNat → b p = a p)
    (loan : ptr+cap ≤ top-8 ∨ top ≤ ptr) (p : Nat) (lo : top-8 ≤ p) (hi : p < top) :
    b p = a p := by
  have byAddr : (regs s.base+regs s.idx).toNat = ptr+pos := by
    rw [base,cursor,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply write
  rw [byAddr]
  omega
"""


def function(routine, module, name, targets):
    encoder = module == 'encoder'
    axes = (range(3),range(2),(-1,0,1),range(2 if name=='write_option' else 1),range(2),range(1),
            range(2 if encoder else 1),range(2 if encoder else 1))
    cases, sites = [], set()
    for args in product(*axes):
        trace = WriteTrace(routine,module,name,args)
        trace.exec(routine, targets)
        trace.verify()
        require(len(trace.indexed) <= 1, 'multiple indexed tag writes')
        cases.append(trace.indexed)
        sites.update(trace.indexed)
    all_sites = sorted(sites)
    code = ','.join(f'({routine.base+4*i},{w})' for i,w in enumerate(routine.words))
    require(all_sites and len(routine.seen) == len(routine.words), 'incomplete tagged-wrapper control coverage')
    require({p for p,_,_,_ in sites} == {routine.base+4*i for i,w in enumerate(routine.words)
            if w & 0xffe0fc00 == 0x38206800}, 'unaccounted raw tag store')
    # Zero identifies a trace with no tag store. Each positive item indexes the exact raw write.
    event = [all_sites.index(items[0])+1 if items else 0 for items in cases]
    labels = ('layout','tag','ordering','empty','success','utf','failed','compact')
    binders = ' '.join(f'({label} : Fin {len(axis)})' for label,axis in zip(labels,axes))
    index = labels[0]+'.val'
    for label, axis in zip(labels[1:],axes[1:]):
        index = f'({index}*{len(axis)}+{label}.val)'
    args = ' '.join(labels)
    src = [f'namespace TagWrite{routine.base}', f'def code : List (Nat × Nat) := [{code}]',
           'def sites : List Indexed := [' + ','.join(f'⟨{pc},{w},{base},{idx}⟩' for pc,w,base,idx in all_sites) + ']',
           f'def events : Array Nat := #{event}', f'def event {binders} := events[{index}]!',
           'theorem words : sites.all (storeOK code) = true := by decide +kernel',
           f'theorem below : ∀ {binders}, event {args} ≠ 0 → ordering.val = 0 := by decide +kernel',
           f'''theorem savedBytes {binders} (which : Fin sites.length) (fired : event {args} = which.val+1)
    (ptr pos cap top : Nat) (classed : roomClass pos cap = ordering.val) (mapped : ptr+cap < 2^64)
    (regs : Nat → BitVec 64) (base : regs sites[which].base = BitVec.ofNat 64 ptr)
    (cursor : regs sites[which].idx = BitVec.ofNat 64 pos) (a b : Nat → UInt8)
    (write : ∀ p, p ≠ (regs sites[which].base+regs sites[which].idx).toNat → b p = a p)
    (loan : ptr+cap ≤ top-8 ∨ top ≤ ptr) (p : Nat) (lo : top-8 ≤ p) (hi : p < top) :
    storeOK code sites[which] = true ∧ b p = a p := by
  have chosen := below {args} (by omega)
  exact ⟨List.all_eq_true.mp words _ (List.getElem_mem _),
    addressIntact (room (classed.trans chosen)) mapped regs _ base cursor a b write loan p lo hi⟩''',
           '#print axioms savedBytes',f'end TagWrite{routine.base}']
    return dict(start=routine.base, name=module+'::'+name, cases=len(event),
                store_pcs=[s[0] for s in all_sites]), '\n'.join(src)


def run(image, corepath, direct, out):
    direct,out=direct.resolve(),out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    raw=corepath.read_bytes()
    core=json.loads(raw)
    ids=bind(core)
    entries=image.core_entries(core)
    targets=dict(put=entries[ids['payload','put_span']][0],get=entries[ids['payload','get_prefix']][0],
                 utf=entries[ids['simdutf8','valid_utf8']][0])
    src=['import LinkSlotMemory','namespace Norito.Release.TagWrites','set_option maxRecDepth 65536',
         'set_option maxHeartbeats 4000000','set_option linter.unusedVariables false',MODEL]
    rows=[]
    for module,names in [('payload',('put_tagged','write_option','write_result')),('encoder',('write_option','write_result'))]:
        for name in names:
            r=AtInstruction(*entries[ids[module,name]])
            summary,decls=function(r,module,name,targets)
            rows.append(summary)
            src.append(decls)
    src.append('end Norito.Release.TagWrites')
    proof=compile_module(out,'TagWriteSlots','\n'.join(src)+'\n',[out,direct])
    receipt=dict(image_sha256=sha(image.data),core_sha256=sha(raw),proof_sha256=proof,entries=rows)
    write_json(out/'link-slot-tags.json',receipt)
    return receipt


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','direct','out'):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    result=run(Image(args.image),args.core,args.direct,args.out)
    print(sum(r['cases'] for r in result['entries']),sum(len(r['store_pcs']) for r in result['entries']))
