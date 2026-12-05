"""Relate byte-preserving body proofs to the unmodified canary checks at every linked release entry."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.guards import expected_guarded_entries,guard_site,semantic_proofs


def run(image,core,out):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    imports,probes=linkage(image);terminal,=[a for a,s in imports.items() if s=='___stack_chk_fail']
    cookie,=[a for a,s in image.bind_names.items() if s==('___stack_chk_guard',1,0)]
    names={base:'::'.join(core['fns'][i]['name'][k] for k in ('module','name')) for i,(base,_) in image.core_entries(core).items()}
    env=dict(os.environ,LEAN_PATH=str(out))
    def compile_source(name,source,proof=False):
        p=out/(name+'.lean'); p.write_text(source)
        subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',p.with_suffix('.olean'),p],cwd=PIN,env=env,check=True)
        if proof:subprocess.run(['leanchecker',name],cwd=PIN,env=env,check=True)
        return p
    for name,source in [('Flow',(HERE.parent/'Flow.lean').read_text()),('GuardModel','import Flow\n'+(HERE/'guards.lean.inc').read_text()),
            ('ShaLoans','import Flow\n'+(HERE/'compose_sha.lean.inc').read_text()),
            ('GuardShaModel','import ShaLoans\nimport GuardModel\n'+(HERE/'guard_indirect_sha.lean.inc').read_text())]:
        compile_source(name,source)
    seq=['import GuardModel','open Norito.Release.Guards Norito.Native.Flow']
    body=['import GuardSequences','import GuardShaModel',(HERE/'guard_indirect_reload.lean.inc').read_text(),
          'open Norito.Release.Guards Norito.Release.GuardSha']
    rows=[]
    for start in image.starts:
        data=words(image._function_bytes(start))
        depths,_=annotate(start,data,set(image.starts),imports,probes)
        gs=guard_site(image,start,data,depths,terminal,cookie)
        if not gs:continue
        i=len(rows);d=max(depths);fp=gs['frameDepth'];off=gs['fp_offset'];g=off-fp
        seq+=semantic_proofs(gs,data,i,cookie,terminal)
        raw=off%2**64
        ptr=f'(s.reg 29+{raw})'
        saved=f'(store64 s.mem {ptr} (guardValue s.mem (slide+{cookie})))'
        body.extend([
            f'theorem guardAfterBody{i} (top : Int) (slide : W) (s t : State)',
            f'    (stack : 0 ≤ top-{d} ∧ top < 2^64)',
            f'    (beforeFP : s.reg 29 = BitVec.ofInt 64 (top-{fp})) (afterFP : t.reg 29 = s.reg 29)',
            f'    (stable : guardValue s.mem (slide+{cookie}) = guardValue t.mem (slide+{cookie}))',
            f'    (body : SameGuard (machineMemory {saved}) (machineMemory t.mem) (top+({g}))) :',
            f'    observes slide {gs["checkAt"]} (decodeAll {gs["checkAt"]} guard{i}) t',
            f'      (fun pc last => pc = {gs["branch"]+4} ∧ last.mem = t.mem) := by',
            f'  have valid := frame_address (g := ({g})) (d := {d}) (by decide +kernel) stack',
            f'  have addr : {ptr} = BitVec.ofInt 64 (top+({g})) := by',
            f'    rw [beforeFP, show ({raw} : W) = BitVec.ofInt 64 ({off}) by decide, ← BitVec.ofInt_add]',
            '    congr 1; omega',
            f'  apply guard{i}Normal slide s t stable',
            f'  rw [afterFP]',
            f'  simpa only [← addr] using savedWord_unchanged valid body',
        ])
        rows.append(dict(name=names[start],start=start,save=gs['save']+12,reload=gs['checkAt']+12*gs['reversed_loads'],
                         next_pc=gs['branch']+4,fail=gs['failure'],theorem=f'guardAfterBody{i}'))
    require({r['name'] for r in rows} == expected_guarded_entries(set(names.values())),
            'changed complete guard inventory')
    compile_source('GuardSequences','\n'.join(seq)+'\n',True)
    p=compile_source('GuardReload','\n'.join(body)+'\n',True)
    report=dict(image_sha256=sha(image.data),source_sha256=sha(p.read_bytes()),entries=rows,
                assumptions=['body preserves its eight saved bytes under the applicable entry contract',
                             'stable process guard, unchanged frame pointer and valid private stack'])
    write_json(out/'reload.json',report)
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args()
    print(len(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['entries']),'epilogues connected')
