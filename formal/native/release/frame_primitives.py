"""Prove linked payload alignment and finalized one-byte CRC results against signed source definitions."""
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_arm import run as machine
from core_expr import Terms, typename
from core_source import inputs
from core_lrat import replay
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module


SPECS = {'payload_start': ('offset','offsetNative'), 'extend_crc': ('step','crcNative')}


def project(image, core, fn, pc, raw, name):
    terms = Terms()
    _, registers, domain = inputs(core, fn, terms)
    paths, rejected = machine(raw, registers, terms, domain, 64, False, pc, image)
    require(paths and not rejected,'partial primitive machine model')
    covers, value = terms.outcomes(paths,64)
    live = {covers.name,value.name}
    lines=[]
    for v, expr in reversed(terms.lines):
        if v.name in live:
            lines.append(f'  let {v.name} : {typename(v.width)} := {expr}')
            live.update(re.findall(r'\b\w+\b',expr))
    require(set(terms.vars) & live <= {'a0','a1'},'primitive result depends on another register')
    return '\n'.join([f'def {name} (a0 a1 : BitVec 64) : Bool × BitVec 64 :=',*reversed(lines),f'  ({covers.name},{value.name})'])


def equality_clause(core,fn,target):
    # The represented word is an unsigned value. Lift to MathInt preserves it.
    def without_lift(expr):
        kind=expr['kind']
        return kind['Lift']['kind'] if isinstance(kind,dict) and 'Lift' in kind else kind
    matches=[]
    for clause in fn['ensures']:
        prop=clause['prop']['kind'].get('Binary')
        if prop and prop[0]=='Eq' and without_lift(prop[1])=='Result':
            rhs=without_lift(prop[2]); callee,actual=rhs['Call']
            require(core['spec_fns'][callee]['name']=={'module':'frame','name':target} and
                    [without_lift(arg) for arg in actual]==[{'Local':p['local']} for p in fn['params']],
                    'changed public frame result contract')
            matches.append(clause)
    require(len(matches)==1,'missing unique frame result equation')


def native_text(image,core):
    entries=image.core_entries(core); blocks=[]; identities={}
    for fid,fn in enumerate(core['fns']):
        name=fn['name']['name']
        if fn['name']['module']!='frame' or name not in SPECS:
            continue
        spec,decl=SPECS[name]; equality_clause(core,fn,spec)
        pc,body=entries[fid]
        blocks.append(project(image,core,fn,pc,body,decl))
        identities[name]={'id':fid,'address':pc,'bytes':len(body),'machine_sha256':sha(body)}
        if name=='payload_start':
            enum=fn['locals'][fn['params'][0]['local']]['ty']['Enum']
            require(core['types'][enum]['Enum']['variants']==['Fixed','Compact','Dense'],'source Layout discriminants changed')
    require(identities.keys()==SPECS.keys(),'missing frame primitive')
    return '\n\n'.join(blocks),identities


def run(image,core,stage,definitions):
    stage=stage.resolve(); stage.mkdir(parents=True,exist_ok=True)
    lib=PIN/'.lake/build/lib/lean'; paths=[stage,definitions,lib]
    blocks,identities=native_text(image,core)
    code=(HERE/'frame_primitives.lean.inc').read_text().replace('NATIVE_PROJECTIONS',blocks)
    sat=subprocess.check_output(['lake','env','which','cadical'],cwd=PIN,text=True).strip()
    implementation, proof_text = code.split('NATIVE_GOALS')
    compile_module(stage,'FramePrimitiveProjection',implementation+'\nend Norito.Release.FramePrimitives\n',paths)
    native_goals, source_join = proof_text.split('SOURCE_JOIN')
    checks={}
    for name, theorem in zip(('offset','crc'),native_goals.split('SECOND_GOAL'),strict=True):
        module='Native'+name.capitalize(); folder=stage/name; folder.mkdir(exist_ok=True)
        src=('import FramePrimitiveProjection\nimport Makoto.Crc64Fold\nimport Std.Tactic.BVDecide\n'
             'namespace Norito.Release.FramePrimitives\n'+theorem+'\nend Norito.Release.FramePrimitives\n'+
             f'namespace {module}.Audit\n'+(HERE.parent/'core_axioms.lean.inc').read_text()+
             f'\nrun_cmd checkCoreAxioms `Norito.Release.FramePrimitives.{name}Correct true\nend {module}.Audit\n')
        file=folder/(module+'.lean');file.write_text(src)
        paths.insert(0,folder);env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),MAKOTO_CORE_LRAT_DIR=str(folder),MAKOTO_CORE_CADICAL=sat)
        subprocess.run(['lean',f'-Dsat.solver={HERE.parent/"core_lrat.py"}','-DwarningAsError=true','-R',folder,'-o',file.with_suffix('.olean'),file],cwd=PIN,env=env,check=True)
        subprocess.run(['leanchecker',module],cwd=PIN,env=env,check=True);replay(folder/'problem.cnf',folder/'refutation.lrat')
        checks[name]={'theorem_sha256':sha(file.read_bytes()),'cnf_sha256':sha((folder/'problem.cnf').read_bytes()),'lrat_sha256':sha((folder/'refutation.lrat').read_bytes())}
    # The regenerated Defs and the existing checked polynomial recurrence are compiled in the same Lean environment.
    contract=(PIN/'audit/Norito/Crc64Contract.lean').read_bytes(); stem=stage/'audit/Norito/Crc64Contract'; stem.parent.mkdir(parents=True,exist_ok=True);stem.with_suffix('.lean').write_bytes(contract)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    subprocess.run(['lean','-DwarningAsError=true','-R',stage,'-o',stem.with_suffix('.olean'),stem.with_suffix('.lean')],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker','audit.Norito.Crc64Contract'],cwd=PIN,env=env,check=True)
    join=compile_module(stage,'FramePrimitiveSource',source_join,paths)
    report=dict(image_sha256=sha(image.data),entries=identities,checks=checks,source_join_sha256=join,
                definitions_sha256=sha((definitions/'MakotoPkg/Defs.lean').read_bytes()),
                theorems=['Norito.Release.FramePrimitives.linkedPayloadStart','Norito.Release.FramePrimitives.linkedExtendCrc'])
    write_json(stage/'frame-primitives.json',report);return report
