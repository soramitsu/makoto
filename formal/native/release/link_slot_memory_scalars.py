"""Prove byte ranges at scalar codec stores from their physical path predicates and source contracts."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import boolean
from core_verify import contract_domain, equivalence, inputs
from flow import words
from frame_kernel import verify
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_seal_progress import bindings
from release.link_slot_memory import proposed_kind
from release.scalar_progress import NAMES

WRITERS = {n for n in NAMES if n.split('::')[1].startswith(('write_', 'put_'))} | {
    'frame::write_word','payload::write_wide','payload::write_char','encoder::write_char',
    'payload::write_bool','encoder::write_bool',
}

MODEL = """
abbrev W := BitVec 64
structure Access where
  pc : Nat
  guard : Bool
  offset : W
  size : Nat

def inside (cap : W) (e : Access) :=
  !e.guard || (decide (e.offset ≤ cap) && decide (BitVec.ofNat 64 e.size ≤ cap + -e.offset))

theorem intact {cap : W} {es : List Access} (all : es.all (inside cap) = true)
    (e : Access) (member : e ∈ es) (used : e.guard = true)
    (out top : Nat) (mapped : out+cap.toNat ≤ 2^64) (different : out+cap.toNat ≤ top-8 ∨ top ≤ out)
    (old new : W → BitVec 8)
    (write : ∀ q : W, q.toNat < (BitVec.ofNat 64 out + e.offset).toNat ∨
      (BitVec.ofNat 64 out + e.offset).toNat+e.size ≤ q.toNat → new q = old q)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) (width : e.size < 2^64) (nonempty : 0 < e.size) : new p = old p := by
  have bound := List.all_eq_true.mp all e member
  simp only [inside,used,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at bound
  rw [← BitVec.sub_eq_add_neg] at bound
  have endBound : (BitVec.ofNat 64 e.size).toNat ≤ (cap-e.offset).toNat := bound.2
  rw [BitVec.toNat_sub_of_le bound.1,show (BitVec.ofNat 64 e.size).toNat = e.size from Nat.mod_eq_of_lt width] at endBound
  have startBound : e.offset.toNat ≤ cap.toNat := bound.1
  have pointer : (BitVec.ofNat 64 out).toNat = out := Nat.mod_eq_of_lt (by omega)
  have addr : (BitVec.ofNat 64 out + e.offset).toNat = out+e.offset.toNat := by
    rw [BitVec.toNat_add_of_lt (by rw [pointer]; omega),pointer]
  apply write; rw [addr]; omega
"""


def join(part, ns, binders, args, cap):
    module = ns + 'Spill'
    source = f"""import {ns}Proof
open {ns}
namespace {module}
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem savedBytes {binders} (valid : domain {args} = true)
    (e : Access) (member : e ∈ events {args}) (live : e.guard = true)
    (out top : Nat) (mapped : out+{cap}.toNat ≤ 2^64)
    (separate : out+{cap}.toNat ≤ top-8 ∨ top ≤ out)
    (old new : W → BitVec 8)
    (write : ∀ q : W, q.toNat < (BitVec.ofNat 64 out + e.offset).toNat ∨
      (BitVec.ofNat 64 out + e.offset).toNat+e.size ≤ q.toNat → new q = old q)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) : new p = old p := by
  have sizes : (events {args}).all (fun x => decide (0 < x.size ∧ x.size < 2^64)) = true := rfl
  have size := of_decide_eq_true (List.all_eq_true.mp sizes e member)
  exact intact (checked {args} valid).2 e member live out top mapped separate old new write p lo hi size.2 size.1
end {module}
open Lean in
run_cmd do
  let allowed := #[`propext,`Quot.sound,`Classical.choice] ++ (← collectAxioms ``{ns}.checked)
  for ax in ← collectAxioms ``{module}.savedBytes do
    unless allowed.contains ax do throwError "unexpected axiom {{ax}}"
"""
    return compile_module(part, module, source, [part])


def project(image, core, entry):
    fid,(pc,body)=entry
    fn=core['fns'][fid]
    name=fn['name']['module']+'::'+fn['name']['name']
    visits, returns, accesses=set(),[],set()
    def returned(guard, counts):
        visits.update(pc+4*i for i in counts)
        returns.append(guard)
    def store(site, guard, index, width, cap):
        accesses.add((site,guard,index,width,cap))
    terms,_,rejected=equivalence(core,fid,body,pc,image,returned,record_slice_store=store)
    values,_,abi=inputs(core,fn,terms)
    domain=contract_domain(fn,terms,values,abi)
    coverage=boolean(False)
    for path in returns:
        coverage=terms.either(coverage,path)
    require(accesses and returns,'missing data-store or return events in '+name)
    cap,={item[-1].name for item in accesses}
    sites={x[0] for x in accesses}
    static={pc+4*i for i,w in enumerate(words(body)) if proposed_kind(w)=='indirect'}
    require(sites<=static,'spurious data store in '+name)
    events=sorted(accesses,key=lambda x:(x[0],x[1].name,x[2].name,x[3]))
    rows='['+','.join(f'⟨{p},{g.name},{offset.name},{size}⟩' for p,g,offset,size,_ in events)+']'
    args=' '.join([*terms.vars,*(['initialBytes'] if terms.memory else []),*sorted(terms.extra_memories)])
    decl=[]
    for key,ty,expr in [('domain','Bool',domain.name),('covered','Bool',coverage.name),('events','List Access',rows)]:
        decl.append(f'def {key} {terms.binders()} : {ty} :=\n'+bindings(terms,expr))
    # Preserve the lifter's shared SSA nodes during reflection. Expanding the
    # List of guarded writes inside the solver duplicates large branch prefixes.
    checks = 'true'
    for _, guard, offset, size, _ in reversed(events):
        valid = terms.bind(f'decide ({offset.name} ≤ {cap}) && decide (({size} : BitVec 64) ≤ {cap} + -{offset.name})', 0)
        step = terms.bind(f'!{guard.name} || {valid.name}', 0)
        checks = terms.bind(f'{step.name} && {checks}', 0).name
    accepted = terms.bind(f'!{domain.name} || ({coverage.name} && {checks})', 0)
    decl.append(f'def certificate {terms.binders()} : Bool :=\n'+bindings(terms,accepted.name))
    return (terms, cap, args, decl), dict(start=pc,machine_sha256=sha(body),
        store_pcs=sorted(sites), excluded_stores=sorted(static-visits),
        other_abi_stores=sorted((static & visits)-sites), path_events=len(events),
        finite_returns=len(returns),excluded_paths=sorted(rejected))


def prove(image, core, entry, out):
    fid = entry[0]
    name = '::'.join(core['fns'][fid]['name'][k] for k in ('module','name'))
    part = out/name.replace('::','-')
    (terms, cap, args, decl), row = project(image, core, entry)
    ns='SlotScalar'+str(fid)
    claim=f'''theorem certified {terms.binders()} : certificate {args} = true := by
  unfold certificate
  bv_decide (config := {{binaryProofs := false, trimProofs := false, timeout := 300}})

theorem checked {terms.binders()} (h : domain {args} = true) :
    covered {args} = true ∧ (events {args}).all (inside {cap}) = true := by
  have ok := certified {args}
  have align : certificate {args} =
      (!domain {args} || (covered {args} && (events {args}).all (inside {cap}))) := by
    rfl
  simpa only [align,h,Bool.not_true,Bool.false_or,Bool.and_eq_true] using ok'''
    source='\n'.join([f'namespace {ns}',MODEL,*decl,claim,f'end {ns}'])
    verify(part,ns+'Proof',ns+'.certified',source,namespace_audit=True)
    composed = join(part, ns, terms.binders(), args, cap)
    row.update(saved_bytes_sha256=composed,
               source_sha256=sha((part/(ns+'Proof.lean')).read_bytes()),
               lrat_sha256=sha((part/'refutation.lrat').read_bytes()))
    return name, row


def check_mutation(image, core, out):
    fid, (start, body) = next((fid, entry) for fid,entry in image.core_entries(core).items()
        if core['fns'][fid]['name'] == {'module':'payload','name':'write_bool'})
    insns = words(body)
    index, = [i for i,w in enumerate(insns) if w == 0x38216909]
    # STRB W9,[X8,X1] uses the cursor. X2 holds the incoming Boolean.
    insns[index] = 0x38226909
    mutated = b''.join(w.to_bytes(4,'little') for w in insns)
    source = ['import Std.Tactic.BVDecide','set_option linter.unusedVariables false']
    for label, candidate, passes in [('Original',body,True),('Mutated',mutated,False)]:
        (terms, cap, _, decl), row = project(image, core, (fid,(start,candidate)))
        values = dict(a0len=1,a1=0,a2=1,observe=0,**{f'flag{i}':0 for i in range(4)})
        require(values.keys() == terms.vars.keys() and terms.memory and not terms.extra_memories,
                'changed Boolean writer ABI')
        args = ' '.join(str(values[v]) for v in terms.vars)+' (fun _ => 0)'
        require(row['store_pcs'] == [start+4*index], 'changed Boolean writer store set')
        source.extend([f'namespace {label}',MODEL,*decl,
             f'theorem oneByte : domain {args} = true ∧ (events {args}).all (inside {values[cap]}) = {str(passes).lower()} := by decide +kernel',
             f'end {label}'])
    proof = compile_module(out, 'ScalarStoreMutation','\n'.join(source)+'\n',[out])
    return dict(pc=start+4*index,original=hex(0x38216909),mutated=hex(insns[index]),proof_sha256=proof)


def run(image, corepath, out, names=WRITERS):
    out=out.resolve()
    raw=corepath.read_bytes()
    core=json.loads(raw)
    entries=[(fid,row) for fid,row in image.core_entries(core).items()
             if '::'.join(core['fns'][fid]['name'][s] for s in ('module','name')) in names]
    require(len(entries)==len(names),'missing requested scalar writer')
    with ThreadPoolExecutor(max_workers=3) as pool:
        rows=dict(pool.map(lambda entry:prove(image,core,entry,out),entries))
    report=dict(image_sha256=sha(image.data),core_sha256=sha(raw),entries=rows,
                store_mutation=check_mutation(image,core,out))
    write_json(out/'link-slot-scalars.json',report)
    return report

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--only',action='append',choices=sorted(WRITERS))
    args=cli.parse_args()
    print(run(Image(args.image),args.core,args.out,set(args.only) if args.only else WRITERS)['entries'].keys())
