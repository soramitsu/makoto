"""Instantiate each actual protected-body theorem on the stored Darwin memory, then execute its exact epilogue."""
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
from release.guards import guard_site

GROUPS={'frame':('FrameGuardEffects','frame-guards.json'),'units':('UnitGuardWrites','unit-guards.json'),
        'sha_fixtures':('ShaFixtureGuards','sha-fixture-guards.json'),'init':('InitialGuard','initial-guards.json'),
        'final':('FinalGuard','final-guards.json'),'digest':('GuardDigest','digest-guards.json'),
        'text':('TextGuard','text-guards.json'),'update':('','sha-guard.json')}


def contracts(key,fid,name,record,depth):
    mod=name.split('::')[0]
    if key in ('frame','units','sha_fixtures'):
        prefix,tr,allowed=('preserved','Norito.Release.GuardWrites.Effects','effects') if key=='frame' else (
            'preserves','Norito.Release.UnitGuards.Walk','allowed' if key=='units' else 'windows')
        return [(prefix+str(fid), f'{tr} top {depth} {allowed}{fid}',None)]
    if key=='init':
        return [('preserved_'+mod,f'writes_{mod}',record['hidden_result_size'])]
    if key=='final':
        return [(f'protected_{mod}_{r["tag"]}',f'windows_{mod}_{r["tag"]}',r['output_bytes']) for r in record['cases']]
    if key=='digest':
        keys=[(f'd{fid}_{r["tag"]}_{int(r["accepted_width"])}',r['result_write_bytes']) for r in record['cases']]
        return [('kept_'+k,'ws_'+k,v) for k,v in keys]
    if key=='text':
        k='publicText' if name=='text::empty' else 'fixture'
        return [('protected_'+k,'permitted_'+k,65544 if k=='publicText' else 0)]
    return [('updateBody','updateWindows',record['context_bytes'])]


def update_model(gs,code,depth,record,report):
    start=gs['start']; first=(gs['save']-start)//4+4;end=(gs['checkAt']-start)//4
    calls=[s for s in report['sites'] if s['caller']==record['routine']]
    require(len(calls)==1,'update must have one stream compressor')
    c=calls[0]
    require(c['block_offset_from_entry_sp']==record['block_from_entry_sp'] and c['caller_stack_bytes']==depth,
            'update block or frame differs between proofs')
    g=gs['fp_offset']-gs['frameDepth']
    ws=[f'⟨.stack,{record["block_from_entry_sp"]},{record["block_bytes"]}⟩',
        f'⟨.stack,{c["state_offset_from_entry_sp"]},{c["state_bytes"]}⟩']
    ws.extend(f'⟨.result,{r["ctx_offset"]},{r["size"]}⟩' for r in record['context_stores'])
    # Refuse unexpected direct or indirect stores. The SHA-specific entry module
    # proves the complementary filtered inventory and its individual argument
    # decodes from the same bytes. Every direct store is independently decoded here.
    checks=['#check guarded'+str(c['pc']),'#check indexedGuard','#check indirectStoreInventory',
            *['#check contextGuard'+str(r['pc']) for r in record['context_stores']]]
    return [*checks,'open Norito.Release.FinalGuard',f'def raw : List Nat := {code[first:end]}',
            'def updateDirect (w : Nat) : Option (Option Window) := do',
            '  match stackAccess w with','  | .unsupported => none','  | .noDirectStore => return none',
            f'  | .store off n => let base : Int := if (w >>> 5)%32 == 29 then -{gs["frameDepth"]} else -{depth}',
            '                    return some ⟨.stack,base+off,n⟩',
            'def direct : List Window := ((raw.mapM updateDirect).getD []).filterMap id',
            'theorem allDirectDecoded : (raw.mapM updateDirect).isSome = true := by decide +kernel',
            'def updateWindows : List Window := direct ++ ['+','.join(ws)+']',
            f'theorem updateBody (top result : Int) (old new : Norito.Release.FinalGuard.Memory)',
            f'    (separate : result+{record["context_bytes"]} ≤ top-{depth} ∨ top ≤ result)',
            f'    (trace : Trace top result {depth} updateWindows old new) :',
            f'    ∀ j : Int, 0 ≤ j → j<8 → new (top+({g})+j)=old (top+({g})+j) :=',
            f'  Norito.Release.FinalGuard.intact (by decide +kernel) separate (by decide +kernel) trace']


def run(image,core,out,groups,reload):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    reload=Path(reload).resolve(); groups={k:Path(v).resolve() for k,v in groups.items()}
    checksum=sha(image.data)
    rld=json.loads((reload/'reload.json').read_bytes());require(rld['image_sha256']==checksum,'stale reload image')
    byname={r['name']:(i,r) for i,r in enumerate(rld['entries'])}
    es=image.core_entries(core)
    names={'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):(i,a,words(raw)) for i,(a,raw) in es.items()}
    imports,probes=linkage(image);cookie,=[a for a,v in image.bind_names.items() if v==('___stack_chk_guard',1,0)]
    terminal,=[a for a,v in imports.items() if v=='___stack_chk_fail']
    checked=[]
    for key,(mod,file) in GROUPS.items():
        group=groups[key];report=json.loads((group/file).read_bytes())
        require(report['image_sha256']==checksum,'partial proof belongs to another release')
        entries=report['updates'] if key=='update' else report['entries']
        for row in entries:
            name=row.get('name',row.get('routine')); fid,base,code=names[name]
            ix,r=byname[name]; depths,_=annotate(base,code,set(image.starts),imports,probes);depth=max(depths)
            gs=guard_site(image,base,code,depths,terminal,cookie)
            require((r['start'],r['save'],r['next_pc'])==(base,gs['save']+12,gs['branch']+4),'reload map mismatch')
            model='GuardShaAt'+str(base) if key=='update' else mod
            text=['import GuardReload','import '+model]
            if key=='update':text.append('import FinalGuard')
            text+=['set_option linter.unusedVariables false','open Norito.Release.Guards Norito.Release.GuardReload']
            if key=='update': text+=update_model(gs,code,depth,row,report)
            fp=gs['frameDepth'];slot=gs['fp_offset']-fp;imm=gs['fp_offset']%2**64
            saved=f'(store64 s.mem (s.reg 29+{imm}) (guardValue s.mem (slide+{cookie})))'
            theorems=[]
            for j,(body,window,cap) in enumerate(contracts(key,fid,name,row,depth)):
                label=f'checkedNormal{fid}_{j}';theorems.append(label)
                if cap is None:
                    nat=True
                    text += [f'theorem {label} (top : Nat) (slide : W) (s t : State)',
                             f'    (fits : {depth} ≤ top ∧ top < 2^64)']
                else:
                    nat=False
                    text += [f'theorem {label} (top result : Int) (slide : W) (s t : State)',
                             f'    (fits : 0 ≤ top-{depth} ∧ top < 2^64)']
                    if cap:text+=[f'    (disjoint : result+{cap} ≤ top-{depth} ∨ top ≤ result)']
                text += [f'    (beforeFP : s.reg 29 = BitVec.ofInt 64 ((top : Int)-{fp}))',
                         f'    (afterFP : t.reg 29 = s.reg 29)',
                         f'    (stable : guardValue s.mem (slide+{cookie}) = guardValue t.mem (slide+{cookie}))']
                if nat:
                    text += [f'    (trace : {window} (natBytes {saved}) (natBytes t.mem)) :']
                else:
                    arg='result' if cap else 'top'
                    text += [f'    (trace : Norito.Release.FinalGuard.Trace top {arg} {depth} {window} (intBytes {saved}) (intBytes t.mem)) :']
                text += [f'    observes slide {gs["checkAt"]} (decodeAll {gs["checkAt"]} guard{ix}) t',
                         f'      (fun pc endState => pc = {gs["branch"]+4} ∧ endState.mem = t.mem) := by',
                         f'  apply guardAfterBody{ix} top slide s t '+('(by omega)' if nat else 'fits')+' beforeFP afterFP stable']
                if nat:
                    text += [f'  have range : {-slot} ≤ top := by omega',
                             f'  simpa only [Int.sub_eq_add_neg] using nat_view range ({body} top fits.1 _ _ trace)']
                else:
                    # The no-external-output fixture is parameterized by top alone.
                    args='top' if key=='text' and not cap else 'top result'
                    text += [f'  exact int_view ({body} {args} _ _ '+('disjoint ' if cap else '')+'trace)']
            path=out/(f'GuardNormal{fid}.lean');path.write_text('\n'.join(text)+'\n')
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,group,group/'domains',group/'object',reload,
                           groups['final'],PIN/'.lake/build/lib/lean'])))
            subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',path.with_suffix('.olean'),path],cwd=PIN,env=env,check=True)
            subprocess.run(['leanchecker',path.stem],cwd=PIN,env=env,check=True)
            checked.append(dict(name=name,guard=slot,check=gs['checkAt'],next_pc=gs['branch']+4,
                                model=path.stem,theorems=theorems,sha256=sha(path.read_bytes())))
    require(len(checked)==len(byname) and {r['name'] for r in checked}==set(byname),'omitted or duplicated guard')
    rpt=dict(image_sha256=checksum,entries=checked,assumptions=['declared ABI loans and private memory, certified called routine write effects, valid stack layout, stable process guard and preserved FP'])
    write_json(out/'normal-guards.json',rpt)
    return rpt


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['image','core','out','reload',*GROUPS]:p.add_argument('--'+k.replace('_','-'),type=Path,required=True)
    a=p.parse_args()
    print(len(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,{k:getattr(a,k) for k in GROUPS},a.reload)['entries']),'complete normal guard checks')
