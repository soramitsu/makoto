"""Check get_prefix termination independently of scalar SAT reflection."""
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import signed, words
from macho import require
from norito import sha,write_json
from release.control_bounds import successors, table_source
from release.acyclic_progress import compile_module


def run(image, core, out, control):
    out = Path(out).resolve(); out.mkdir(parents=True,exist_ok=True)
    fid, = (i for i,f in enumerate(core['fns']) if f['name']=={'module':'payload','name':'get_prefix'})
    base, data = image.core_entries(core)[fid]
    code = words(data)
    visiting, credits = set(), {}
    def key(p,i,b):
        return 256*p+4*i+b

    @cache
    def rank(p,i=0,b=0):
        state = key(p,i,b)
        require(state not in visiting and i<=10, 'unbounded compact shift loop')
        visiting.add(state)
        delta = p-base
        require(0<=delta<4*len(code) and delta%4==0,'invalid prefix PC')
        w = code[delta//4]
        n=1
        if 36<=delta<104:
            def to(q):
                return rank(q,i,b) if base+36<=q<base+104 else rank(q)
            if delta==36:
                kids=[rank(p+4)]
            elif delta==52:
                kids=[rank(p+4,i,c) for c in range(3)]
            elif delta in (56,64):
                n=2; br=code[delta//4+1]; dst=p+4+4*signed((br>>5)%2**19,19)
                taken = 7*i!=63 if delta==56 else b!=1
                kids=[to(dst if taken else p+8)]
            elif delta==84:
                dst=p+4*signed((w>>5)%2**14,14);kids=[to(p+4 if b==2 else dst)]
            elif delta==88:
                kids=[rank(p+4,i+1,b)]
            elif delta==96:
                n=2; br=code[delta//4+1]; dst=p+4+4*signed((br>>5)%2**19,19)
                kids=[to(p+8),to(dst)]
            else:
                kids=[to(p+4)]
        else:
            _,dests=successors(p,w,{},set(),set(),None)
            require(all(q==base+36 or not base+36<q<base+104 for q in dests),'jump into compact register projection')
            kids=[rank(q) for q in dests]
        visiting.remove(state)
        credits[state]=n+max(kids,default=0)
        return credits[state]

    bound=rank(base)
    require(bound<=142,'native prefix progress exceeds scalar cap')
    rows=[(key_,0,credit,0,0) for key_,credit in sorted(credits.items())]
    # Freeze the shift within the loop and check the original rank on one
    # concrete continuing path. The changed ADD remains a decoded operation.
    incr=key(base+88,0,2)
    source=['import ControlBounds','set_option maxRecDepth 65536','set_option maxHeartbeats 0',
            (HERE/'acyclic_progress_prefix.lean.inc').read_text(),'namespace Norito.Release.PrefixControl',
            'open Norito.Release.Bounds',f'def base := {base}',f'def raw : Array Nat := #{code}',f'def ranks : Table := {table_source(rows)}',
            f'theorem rankChecked : checked raw {base} ranks = true := by decide +kernel',
            f'theorem entryCredit : creditAt ranks (key {base} 0 0) = {bound} := by decide +kernel',
            'theorem prefixReturns (branch : Nat → Bool) (byte : Nat → BitVec 8) :',
            f'    ∃ n, Run (program raw {base}) branch byte (key {base} 0 0) n ∧ n ≤ {bound} := by',
            f'  obtain ⟨n,done,lim⟩ := finish rankChecked branch byte (key {base} 0 0) (by rw [entryCredit]; decide)',
            '  rw [entryCredit] at lim','  exact ⟨n,done,by omega⟩',
            f'def frozenShift := raw.set! {88//4} 0x110001ad',
            f'theorem stuckShift : program frozenShift {base} {incr} = some (.go 1 {key(base+92,0,2)}) ∧',
            f'    ((program frozenShift {base} {incr}).map (fits (creditAt ranks) {incr})).getD false = false := by decide +kernel',
            'end Norito.Release.PrefixControl','#print axioms Norito.Release.PrefixControl.prefixReturns']
    digest=compile_module(out,'PrefixControl','\n'.join(source)+'\n',[out,Path(control).resolve()])
    report=dict(image_sha256=sha(image.data),code_sha256=sha(data),source_sha256=digest,start=base,
                bound=bound,abstract_states=len(credits),shift_mutation=base+88)
    write_json(out/'prefix-control.json',report)
    return report
