"""Certify the decoded output ranges of field backpatches, prefixed slices and owned Text writes."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from field_marks import bind as bind_fields
from flow import linkage
from length_write import Trace, W, arith, core_binding, lit, width_partition_lemmas
from macho import Image, require
from norito import sha, write_json
from release import container_bulk, container_writers, fields, memory_domains
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind
from release.link_slot_memory_arguments import immediate_store
from release.link_slot_memory_tags import AtInstruction
from span_calls import bind as bind_bulk


MODEL = """
open Norito.Release.LinkSlotMemory
abbrev Window := Int × Int
def fits (limit : Int) (w : Window) : Bool := decide (0 ≤ w.1 ∧ w.1+w.2 ≤ limit)
inductive Effects (base : Int) (windows : List Window) :
    (Int → BitVec 8) → (Int → BitVec 8) → Prop where
  | done (m) : Effects base windows m m
  | step (used : r ∈ windows) (write : writesWithin a mid (base+r.1) (base+r.1+r.2))
      (rest : Effects base windows mid b) : Effects base windows a b

theorem safe {base limit top w a b} (ok : w.all (fits limit) = true)
    (loan : base+limit ≤ top-8 ∨ top ≤ base) (trace : Effects base w a b) : savedBytes a b top := by
  induction trace with
  | done => intro i _ _; rfl
  | @step r a mid b used write rest ih =>
    have fit := List.all_eq_true.mp ok r used
    simp only [fits,decide_eq_true_eq] at fit
    apply trans _ ih
    apply inLoan write _ loan
    omega
"""


class ObserveStores:
    def store(self, offset, value, width, continuation=False):
        self.rows.append((self.routine.pc,offset.term,str(width)))
        super().store(offset,value,width,continuation)


class FieldStores(ObserveStores, fields.FieldTrace):
    pass


class PrefixStores(ObserveStores, Trace):
    pass


def case_theorem(name, hypotheses, writes, base_bound=True):
    ws = '[' + ','.join(f'({off},{width})' for off,width in writes) + ']'
    binder = '' if base_bound else '(base : Int)'
    proof = ("simp [fits]\n  repeat' constructor\n  all_goals omega" if writes else "rfl")
    return f'''theorem {name} {hypotheses} {binder} (top : Int) (a b : Int → BitVec 8)
    (loan : base+lim ≤ top-8 ∨ top ≤ base) (trace : Effects base {ws} a b) :
    savedBytes a b top := by
  apply safe (limit := lim) _ loan trace
  {proof}
'''


def field(r, imports):
    source = [fields.PARTITION,*width_partition_lemmas()]
    sites, call_sites = set(), set()
    for layout,k,region in fields.field_cases():
        t = FieldStores(layout,k,region)
        t.routine, t.rows = r,[]
        fields.execute(r,imports,t)
        name = f'field_{layout}_{k}_{region}'
        source.append(t.lemma(name+'Guards'))
        writes = [(off,width) for pc,off,width in t.rows]
        sites.update(pc for pc,_,_ in t.rows)
        if t.moves:
            # execute proves the actual memmove destination and count against these expressions.
            writes.append((f'pos+{t.reserved}+{t.extra}', 'v'))
            call_sites.update(r.base+off for off in r.seen if r.words[off//4] >> 26 == 37)
        source.append(case_theorem(name,t.hypotheses(),writes))
    static = {r.base+4*i for i,w in enumerate(r.words) if proposed_kind(w)=='indirect'}
    visited={r.base+off for off in r.seen}
    require(sites==static & visited, 'unaccounted source-valid backpatch store')
    return source, dict(start=r.base, indirect_store_pcs=sorted(static), traced_indirect=sorted(sites),
                       source_unreachable_stores=sorted(static-visited), callee_write_sites=sorted(call_sites))


def bulk(r, text, imports):
    source, sites = [], set()
    stem = 'text' if text else 'span'
    container_bulk.preflight(r,text)
    for compact in (False, True):
        for k in range(1,(4 if text else 11) if compact else 2):
            t = PrefixStores(k,'fit',compact)
            t.routine, t.rows = r,[]
            if text:
                t.hi = min(t.hi,65536)
            room = arith(t.end,'-',t.start)
            if text and not compact:
                # The matched ADD X10,X9,X1 points at data+pos. Decode every width and displacement.
                expect = [(0,1),(1,1),(2,4),(6,2)]
                for i,delta in enumerate((0x104,0x10c,0x110,0x114)):
                    base, off, width = immediate_store(r.get(delta))
                    require((base,off,width)==(10,*expect[i]),'wrong fixed Text length write')
                    t.rows.append((r.base+delta,f'pos+{off}',str(width)))
            else:
                if text:
                    regs={1:t.start,3:'src',8:t.end,9:'data',10:lit(int(compact)),11:room,19:t.value}
                    region=(0x90,0x150,regs)
                else:
                    regs={1:'src',2:t.value,8:t.start,9:lit(int(compact)),10:t.end,11:'data',12:room,19:t.value}
                    region=(0x90,0x13c,regs)
                container_writers.execute(r,t,'write' if text else 'put_span',int(compact),False,False,False,region)
            source.append(t.lemma(f'{stem}Guards{int(compact)}_{k}'))
            sites.update(pc for pc,_,_ in t.rows)
            writes = [(off,width) for _,off,width in t.rows]
            writes.append((f'pos+{t.width}','v'))
            hypotheses=(f'(v pos lim : Int) (_hv : {t.lo} ≤ v ∧ v < {t.hi}) '
                        f'(_hp : 0 ≤ pos ∧ pos < {W}) (_hl : 0 ≤ lim ∧ lim < {W}) '
                        f'(_space : pos+{t.width}+v ≤ lim)')
            source.append(case_theorem(f'{stem}Writes{int(compact)}_{k}',hypotheses,writes,False))
    container_bulk.copy_tail(r,text,imports)
    site = 0x224 if text else 0x1d0
    for positive in (False,True):
        source.append(memory_domains.bulk_path(r,text,positive,site))
    static={r.base+4*i for i,w in enumerate(r.words) if proposed_kind(w)=='indirect'}
    visited={r.base+i for i in r.seen}
    require(static & visited == sites,'unaccounted store on the source-valid prefix/copy path')
    return source,dict(start=r.base,indirect_store_pcs=sorted(static),traced_indirect=sorted(sites),
                       source_unreachable_stores=sorted(static-visited),callee_write_sites=[r.base+site])


def run(image, corepath, direct, out):
    direct,out=direct.resolve(),out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    raw=corepath.read_bytes()
    core=json.loads(raw)
    core_binding(core)
    bind_fields(core)
    ids=bind_bulk(core)
    entries=image.core_entries(core)
    imports,_=linkage(image)
    source=['import LinkSlotMemory','namespace Norito.Release.PrefixSlots','open Norito.Release.LinkSlotMemory',
            'set_option maxRecDepth 65536','set_option maxHeartbeats 2000000','set_option linter.unusedVariables false',
            'def W : Nat := 2^64','def wadd (a b : Nat) : Nat := if a+b < W then a+b else a+b-W',
            'def wsub (a b : Nat) : Nat := if b ≤ a then a-b else W+a-b',
            (HERE.parent/'LengthWrite.lean.inc').read_text(),MODEL]
    results={}
    for mod,name in [('payload','finish_field'),('payload','put_span'),('text','write')]:
        r=AtInstruction(*entries[ids[mod,name]])
        theorem,record=field(r,imports) if name=='finish_field' else bulk(r,mod=='text',imports)
        results[mod+'::'+name]=record
        source.extend(theorem)
    source.extend(['#print axioms field_1_10_fit','#print axioms textWrites1_3','#print axioms spanWrites1_10',
                   'end Norito.Release.PrefixSlots'])
    proof=compile_module(out,'PrefixSlots','\n'.join(source)+'\n',[out,direct])
    report=dict(image_sha256=sha(image.data),core_sha256=sha(raw),proof_sha256=proof,entries=results)
    write_json(out/'link-slot-prefixes.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','direct','out'):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    report=run(Image(args.image),args.core,args.direct,args.out)
    print({name:len(row['indirect_store_pcs']) for name,row in report['entries'].items()})
