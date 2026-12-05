"""Prove physical byte ranges of the private literal formatter for all slice and cache states."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import Terms
from flow import linkage, literal, words
from literal_cache import Cache
from literal_io import Sample, bind
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack
from release.acyclic_progress import compile_module
from release.frame_seal_progress import bindings, sequence
from release.link_slot_memory import proposed_kind
from release.literal_format_progress import Trace, path_claim


class WriteTrace(Trace):
    def access(self, addr, size, value=None):
        if value is not None and not isinstance(addr, Stack):
            pc = self.visits[-1]
            if isinstance(addr, Cache):
                region, base = (('first','a'),('second','b'))[addr.slot]
                self.events_at_pc.append((pc,region,f'{base}+{addr.offset}',str(size)))
            else:
                self.events_at_pc.append((pc,'output',addr.term.name,str(size)))
            self.store_pcs.add(pc)
        return super().access(addr,size,value)

    def call(self, dest):
        if self.imports.get(dest) in ('_memcpy','_memmove'):
            self.events_at_pc.append((self.visits[-1],'output',self.reg[0].term.name,self.reg[2].term.name))
        return super().call(dest)


def sample_rows(image, ids, imports, bits):
    terms = Terms()
    samples = (Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),
               Sample(body_utf=0),Sample(tag=0),Sample(body=0),Sample(tag=0,body=0))
    for sample in samples:
        state = WriteTrace(image, ids, imports, terms, sample, (bits&1,bits>>1))
        state.visits, state.decisions, state.calls, state.geometry = [], [], [], {}
        state.events_at_pc, state.store_pcs = [], set()
        state.trace(ids['cache'])
        state.check_updates(sample)
        yield state


def prove_rows(image, core, ids, imports, bits, folder):
    ns, routes, _, args, binders = path_claim(image,core,folder,bits,ids['crc'])
    states = list(sample_rows(image,ids,imports,bits))
    require(len(routes)==len(states),'formatter branch count changed')
    name = f'LiteralWindows{bits}'
    code = [f'import {ns}','import LiteralMachine',f'namespace {name}',f'open LiteralWrite {ns}',
            'set_option maxRecDepth 65536','set_option maxHeartbeats 4000000',
            'set_option linter.unusedVariables false','set_option linter.unusedSimpArgs false']
    rows = []
    trace_type = f'Run {args} a b'
    stores, visits, copies = set(), set(), set()
    for (j,fixed,_,n,_),state in zip(routes,states):
        actual = sequence(f'({pc},{v.term.name})' for pc,v in state.decisions)
        expected = sequence(f'({pc},{str(bool(v.sample)).lower()})' for pc,v in state.decisions)
        require(expected==fixed and n==len(state.visits),'formatter guard sequence changed')
        events = state.events_at_pc
        observed = sequence(f'⟨{pc},.{region},{addr},{width}⟩' for pc,region,addr,width in events)
        abi_args = f'{args} a b'
        ev = f'events{j} {abi_args}'
        code.extend([f'def events{j} {binders} (a b : LiteralWrite.W) : List Event :=',
                     bindings(state.terms,observed),
                     f'def actual{j} {binders} : List (Nat × Bool) :=',bindings(state.terms,actual),
                     f'theorem operands{j} {binders} : actual{j} {args} = eval{j} {args} := rfl',
                     f'theorem replay{j} {binders} (a b : LiteralWrite.W) (path : actual{j} {args} = fixed{j}) :',
                     f'    sites env start raw {n} start (actual{j} {args}) = some (({ev}).map Event.pc) := by',
                     f'  rw [path]; change sites env start raw {n} start fixed{j} = some {sequence(str(pc) for pc,*_ in events)}; decide +kernel',
                     f'theorem bounds{j} {binders} (a b : LiteralWrite.W) (ok : valid {args} = true)',
                     f'    (path : actual{j} {args} = fixed{j}) (ha : a.toNat+2 < 2^64) (hb : b.toNat+2 < 2^64) :',
                     f'    ∀ e ∈ {ev}, fits out cap a b e := by'])
        if any(r=='output' for _,r,_,_ in events):
            code.extend(['  have ho : out ≤ 0xffffffffffffffff-cap := by',
                         '    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok; exact ok.1.1.2',
                         '  have choice := congrArg (fun xs : List (Nat × Bool) => (xs.take 3).map Prod.snd) path',
                         '  change [!(decide (cap ≥ 6)), !(decide (cap-6 ≥ tagLen)),',
                         '    decide (bodyLen ≥ cap-6-tagLen) && (bodyLen-(cap-6-tagLen) != 0)] = [false,false,false] at choice',
                         f'  simp [{ns}.armHI] at choice',
                         '  obtain ⟨room, lengths⟩ := toNatRoom out cap tagLen bodyLen ho (by bv_omega) (by bv_omega) (by bv_omega)'])
        code.append(f'  intro e mem; simp [events{j}] at mem')
        if events:
            code.extend(['  rcases mem with '+' | '.join(['rfl']*len(events)),
                         '  all_goals simp [fits,loan,BitVec.toNat_add] <;> omega'])
        if bits==0 and j==0:
            removed = next(pc for pc,region,_,_ in events if region=='output' and pc in state.store_pcs)
            at = (removed-image.address(ids['cache']))//4
            pcs = sequence(str(pc) for pc,*_ in events)
            code.extend([f'theorem missingStoreRejected : sites env start (raw.set! {at} 0xd503201f) {n} start fixed{j} ≠ some {pcs} := by decide +kernel',
                         f'run_cmd {ns}.Audit.checkCoreAxioms `{name}.missingStoreRejected false'])
        rows.append((j,n,ev,any(dest==ids['crc'] for _,dest in state.calls)))
        stores.update(state.store_pcs); visits.update(state.visits)
        copies.update(pc for pc,*_ in events if pc not in state.store_pcs)
    code += [f'inductive Run {binders} (a b : LiteralWrite.W) : List Event → Prop where']
    for j,n,ev,_ in rows:
        code += [f'  | r{j} (selected : actual{j} {args} = fixed{j})',
                 f'      (abi : abi{j} {args} = true)',
                 f'      (decoded : sites env start raw {n} start (actual{j} {args}) = some (({ev}).map Event.pc)) : {trace_type} ({ev})']
    code += [f'theorem complete {binders} (a b : LiteralWrite.W) (ok : valid {args} = true) :',
             f'    ∃ es, {trace_type} es := by',
             f'  rcases partition {args} ok with '+' | '.join(['h']*len(rows))]
    for j,_,ev,crc in rows:
        code += [f'  · have path := (operands{j} {args}).trans h.1',
                 f"    exact ⟨_,Run.r{j} path h.{'2.1' if crc else '2'} (replay{j} {args} a b path)⟩"]
    code += [f'theorem savedBytes {binders} (a b : LiteralWrite.W) (ok : valid {args} = true)',
             '    (ha : a.toNat+2 < 2^64) (hb : b.toNat+2 < 2^64)',
             f'    (run : {trace_type} es) (effects : Effects es before after) (p : LiteralWrite.W)',
             '    (separate : ∀ r, p.toNat < (loan out cap a b r).1.toNat ∨',
             '      (loan out cap a b r).1.toNat + (loan out cap a b r).2.toNat ≤ p.toNat) : after p = before p := by',
             '  apply preserves effects _ p separate; cases run with']
    for j,_,_,_ in rows:
        code += [f'  | r{j} path _ _ => exact bounds{j} {args} a b ok path ha hb']
    code += [f'run_cmd {ns}.Audit.checkCoreAxioms `{name}.complete false',
             f'run_cmd {ns}.Audit.checkCoreAxioms `{name}.savedBytes false',f'end {name}']
    digest = compile_module(folder,name,'\n'.join(code)+'\n',[folder,folder.parent])
    return stores,visits,copies,digest


def run(image, corepath, out):
    out = out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    source = corepath.read_bytes()
    core = json.loads(source)
    _,ids = bind(image,core)
    start,raw = image.symbol(ids['cache'])
    imports,_ = linkage(image)
    foreign = sorted(p for p,s in imports.items() if s in ('_memcpy','_memmove'))
    for name,file in [('Flow',HERE.parent/'Flow.lean'),('ControlBounds',HERE/'ControlBounds.lean.inc'),
                      ('GuardModel',HERE/'guards.lean.inc'),('LinkRegister',HERE/'link_register.lean.inc'),
                      ('LinkSlotMemory',HERE/'link_slot_memory.lean.inc'),('LiteralWrite',HERE/'link_slot_memory_literal.lean.inc')]:
        content = file.read_text()
        compile_module(out,name,('import Flow\n' if name=='GuardModel' else '')+content,[out])
    machine = f"""import LiteralWrite
namespace LiteralWrite
def start := {start}
def raw : Array Nat := {literal(words(raw))}
def env : Norito.Native.Flow.Env := ⟨#[{ids['utf']},{ids['crc']}],{literal(foreign)},#[],#[]⟩
end LiteralWrite
"""
    compile_module(out,'LiteralMachine',machine,[out])
    def one(bits):
        return prove_rows(image,core,ids,imports,bits,out/f'cache{bits}')
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(one,range(4)))
    stores,visits,copies = (set.union(*(r[i] for r in results)) for i in range(3))
    all_stores = {start+4*i for i,w in enumerate(words(raw)) if proposed_kind(w)=='indirect'}
    require(all_stores & visits==stores,'a physical formatter store is missing from the footprint')
    report = dict(image_sha256=sha(image.data),core_sha256=sha(source),start=start,
                  indirect_store_pcs=sorted(all_stores),reached_indirect_stores=sorted(stores),
                  source_unreachable_stores=sorted(all_stores-visits),memcpy_pcs=sorted(copies),
                  source_paths=sum(9 for _ in results),mutation='remove a reached output STRB',theorems={f'LiteralWindows{i}':r[3] for i,r in enumerate(results)})
    write_json(out/'link-slot-literal.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','out'):
        parser.add_argument(arg,type=Path)
    args=parser.parse_args()
    print(run(Image(args.image),args.core,args.out))
