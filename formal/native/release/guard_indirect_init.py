"""Decode all writes in both protected SHA constructors and prove their canaries survive."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.guards import guard_site
import sha_initial


def writes(ops,base,depth,fp):
    result=[]
    for i,w in enumerate(ops):
        size=None
        pair=w&0xffc00000
        if pair in (0xad000000,0xa9000000,0x29000000):
            n={0xad000000:16,0xa9000000:8,0x29000000:4}[pair]
            off,size=n*signed((w>>15)%128,7),2*n
        elif w&0xffe00c00==0x3c800000:
            off,size=signed((w>>12)%512,9),16
        elif pair==0xf9000000:
            off,size=8*((w>>10)%4096),8
        if size is not None:
            rn=w>>5&31
            obj,disp={31:('stack',-depth),29:('stack',-fp),8:('result',0)}[rn]
            result.append(dict(pc=base+4*i,region=obj,offset=disp+off,size=size))
    return result


def run(image,core,out):
    out=Path(out).resolve(); out.mkdir(parents=True,exist_ok=True)
    entries=image.core_entries(core)
    imports,probes=linkage(image); terminal,=[a for a,n in imports.items() if n=='___stack_chk_fail']
    cookie,=[a for a,i in image.bind_names.items() if i==('___stack_chk_guard',1,0)]
    source=['import Lean','set_option linter.unusedVariables false',(HERE/'guard_indirect_final.lean.inc').read_text(),
            (HERE/'guard_indirect_init.lean.inc').read_text(),'open Norito.Release.FinalGuard Norito.Release.InitGuard']
    rows=[]
    for i,(base,raw) in entries.items():
        fn=core['fns'][i]; mod=fn['name']['module']
        if mod not in ('sha2','sha512') or fn['name']['name']!='new': continue
        code=words(raw); depths,_=annotate(base,code,set(image.starts),imports,probes)
        gs=guard_site(image,base,code,depths,terminal,cookie)
        fp,depth=gs['frameDepth'],max(depths)
        start,end=(gs['save']-base)//4+4,(gs['checkAt']-base)//4
        require(all(v==depth for v in depths[start:end]),'unstable guarded frame')
        g=gs['fp_offset']-fp; ops=code[start:end]
        rowspec=writes(ops,base+start*4,depth,fp)
        tags=range(len(core['types'][fn['locals'][0]['ty']['Enum']]['Enum']['variants'])) if fn['params'] else [None]
        seen=set()
        for t in tags:
            expected=sha_initial.initial(core,fn,t); cap=len(expected)
            got,path=sha_initial.execute(image,base,code,cap,t); seen.update(path)
            require(got==expected,'constructor result differs from Core')
        require(set(range(len(code)))-seen=={(gs['failure']-base)//4},'uncovered normal path')
        source += [f'def words_{mod} : List Nat := ['+','.join(map(str,ops))+']',
                   f'def writes_{mod} : List Window := ['+','.join(f'⟨.{w["region"]},{w["offset"]},{w["size"]}⟩' for w in rowspec)+']',
                   f'theorem decoded_{mod} : body words_{mod} {depth} {fp} = some writes_{mod} := by decide +kernel',
                   f'theorem safe_{mod} : writes_{mod}.all (safe {depth} {cap} ({g})) = true := by decide +kernel',
                   f'theorem preserved_{mod} (top result : Int) (old new : Memory)',
                   f'    (valid : result+{cap} ≤ top-{depth} ∨ top ≤ result) (actual : Trace top result {depth} writes_{mod} old new) :',
                   f'    ∀ j : Int, 0 ≤ j → j < 8 → new (top+({g})+j) = old (top+({g})+j) :=',
                   f'  intact (by decide +kernel) valid safe_{mod} actual']
        row=dict(name=mod+'::new',tags=len(tags),depth=depth,guard=g,writes=rowspec,hidden_result_size=cap)
        if mod=='sha512':
            # Redirect the real 16-byte STUR Q0,[X8,#8] to FP-16. Both
            # destination and frame stay in bounds, but 8 guard bytes overlap.
            at,=[i for i,w in enumerate(ops) if w==0x3c808100]
            word=0x3c9f03a0
            mutated=ops.copy(); mutated[at]=word
            source += [f'theorem mutated_destination : effect {word} {depth} {fp} = some [⟨.stack,{-fp-16},16⟩] := by decide +kernel',
                       f'theorem mutated_overlaps : ((body {mutated} {depth} {fp}).map (fun ws => ws.all (safe {depth} {cap} ({g})))) = some false := by decide +kernel']
            row['mutation']=dict(pc=base+4*(start+at),original=ops[at],replacement=word,reason='in-bounds stack store overlaps canary')
        rows.append(row)
    require(len(rows)==2,'missing protected constructor')
    f=out/'InitialGuard.lean'; f.write_text('\n'.join(source)+'\n'); env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',f.with_suffix('.olean'),f],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker',f.stem],cwd=PIN,env=env,check=True)
    d=dict(image_sha256=sha(image.data),proposal_sha256=sha(f.read_bytes()),entries=rows,
           assumptions=['declared hidden result storage is valid and disjoint from the private stack'])
    write_json(out/'initial-guards.json',d)
    return d


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args()
    print(len(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['entries']),'constructors protected')
