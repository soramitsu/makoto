"""Compose the main SIMD progress certificate with the linked short-scalar return proof."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN,words,linkage
from macho import Image,require
from norito import sha,write_json
from release import utf8_progress as vector,utf8_progress_scalar as scalar
from utf8 import Routine, Simd


def finish(image,core,out,vec,short):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    vec=Path(vec).resolve();short=Path(short).resolve()
    v=json.loads((vec/'utf8-progress.json').read_bytes());s=json.loads((short/'utf8-scalar-progress.json').read_bytes())
    checksum=sha(image.data)
    require(v['image_sha256']==s['image_sha256']==checksum,'mixed UTF-8 candidate images')
    cap=s['scalar_linear']['maximum'];base=v['start'];scale=v['scale']
    entries=image.core_entries(core)
    ids={fn['name']['module']:i for i,fn in enumerate(core['fns']) if fn['name']['name']=='valid_utf8'}
    wrap,data=entries[ids['payload']]; ws=words(data)
    head=(0x370-0x220)//4; start=0x220//4;size=(0x430-0x220)//4
    data=image._function_bytes(base)
    example=Simd(Routine(base,data),image)
    example.data=[255]*64; example.x[1]=0
    example.run(0x1e8,0x204)
    require(example.x[8]==('le32',(('max',(255,)*16),0,0,0)),'concrete 64-byte input does not set the TBNZ condition')
    memcpy,=[q for q,sym in linkage(image)[0].items() if sym=='_memcpy']
    ops,_,_,_=vector.certificate(base,words(data),memcpy)
    path=[base+0x1d8]
    while path[-1]!=v['mutation']['pc']:
        cur=ops[path[-1]]
        require(cur[0] in ('next','atLeast'),'unexpected witness branch')
        q=cur[1] if cur[0]=='next' else cur[2] if 64>=cur[1] else cur[3]
        require(q not in path,'cyclic witness prefix')
        path.append(q)
    source=['import Utf8Progress','import Utf8ScalarProgress','set_option linter.unusedVariables false',
            (HERE/'utf8_progress_complete.lean.inc').read_text(),'namespace Norito.Release.Utf8Progress',
            'open Norito.Release.Utf8Scalar',
            'def follows : List Nat → Nat → Bool',
            '  | [],_ => false | [_],_ => true',
            '  | p::q::ps,n => match decodedTable p with',
            '    | none => false | some r => match eval r.op n true 0 with',
            '      | .next t m => t == q && follows (q::ps) m | _ => false',
            f'theorem reachesMutation : entry 0 64 64 = some {path[0]} ∧ follows {path} 64 = true ∧',
            '    ((List.replicate 16 (255 : Nat)).foldl max 0 &&& 128) ≠ 0 := by decide +kernel',
            f'theorem sameScalarWords : raw.extract {start} ({start}+{size}) = Utf8Scalar.code := by decide +kernel',
            f'def nativeCost (pc : Nat) := if (raw[(pc-{base})/4]?.getD 0) &&& 0xffc003ff = 0xf100005f then 2 else 1',
            f'theorem validatorTerminates (first last size : Nat) (fits : first<2^64 ∧ last<2^64 ∧ size<2^64)',
            '    (choices : Nat → Nat → Bool) (clobbers : Nat → BitVec 64) (bytes : Nat → Bool) :',
            '    ∃ pc steps ret, entry first last size = some pc ∧',
            f'      Run decodedTable nativeCost {head} choices clobbers bytes pc (entryCount first last size) steps ret ∧',
            f'      19+steps ≤ {2*scale}*(last-first)+{19+2*scale+cap} := by',
            '  obtain ⟨pc,started,h⟩ := vectorOrScalarExit first last size fits',
            f'  have tail : ∀ n, 0<n → n<16 → ∀ select, ∃ steps ret, Utf8Scalar.Runs Utf8Scalar.code select (Utf8Scalar.pack {head} n 0 0) steps ret ∧ steps ≤ {cap} := by',
            '    intro n lo hi select',
            '    obtain ⟨dt,e,done,_,_,max,_⟩ := scalarTerminates n lo (by omega) select',
            '    exact ⟨dt,e,done,max⟩',
            '  have cost : ∀ pc, nativeCost pc ≤ 2 := by intro pc; unfold nativeCost; split <;> decide',
            '  obtain ⟨dt,e,done,max⟩ := join cost tail choices clobbers bytes h',
            '  exact ⟨pc,dt,e,started,done,by omega⟩',
            f'def payloadWords : List Nat := {ws}',
            'def wrapperTarget (pc : Nat) (w : List Nat) : Option Nat := do',
            '  let [sp,fp,setup,load,copy,arg,bl,restore,free,ret] := w | none',
            '  guard ([sp,fp,setup,load,copy,arg,restore,free,ret] == [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x910003e0,0xa9417bfd,0x910083ff,0xd65f03c0])',
            '  guard (bl >>> 26 == 37)',
            '  Norito.Native.Flow.target (pc+24) (bl%2^26) 26',
            f'theorem payloadCallsValidator : wrapperTarget {wrap} payloadWords = some {base} := by decide +kernel',
            f'theorem payloadTerminates (first last size : Nat) (fits : first<2^64 ∧ last<2^64 ∧ size<2^64)',
            '    (choices : Nat → Nat → Bool) (clobbers : Nat → BitVec 64) (bytes : Nat → Bool) :',
            f'    wrapperTarget {wrap} payloadWords = some {base} ∧',
            '    ∃ pc steps ret, entry first last size = some pc ∧',
            f'      Run decodedTable nativeCost {head} choices clobbers bytes pc (entryCount first last size) steps ret ∧',
            f'      10+19+steps ≤ {2*scale}*(last-first)+{29+2*scale+cap} := by',
            '  obtain ⟨pc,dt,e,started,done,max⟩ := validatorTerminates first last size fits choices clobbers bytes',
            '  exact ⟨payloadCallsValidator,pc,dt,e,started,done,by omega⟩',
            'end Norito.Release.Utf8Progress',
            '#print axioms Norito.Release.Utf8Progress.validatorTerminates',
            '#print axioms Norito.Release.Utf8Progress.payloadTerminates']
    f=out/'Utf8Complete.lean';f.write_text('\n'.join(source)+'\n')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,vec,short])))
    proc=subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',f.with_suffix('.olean'),f],cwd=PIN,env=env,capture_output=True,text=True)
    if proc.returncode:raise ValueError(proc.stdout+proc.stderr)
    (out/'axiom-audit.log').write_text(proc.stdout)
    subprocess.run(['leanchecker',f.stem],cwd=PIN,env=env,check=True)
    rpt=dict(name='simdutf8::valid_utf8',start=base,payload_start=wrap,image_sha256=checksum,source_sha256=sha(f.read_bytes()),entries=['simdutf8::valid_utf8','payload::valid_utf8'],
             scope='all 64-bit slice bounds, valid readable slice and private stack, Darwin memcpy returns under its checked sub-16-byte domain',
             main_instruction_bound=f'{2*scale}*(end-start)+{19+2*scale+cap}',payload_additional_words=len(ws),
             scalar_maximum=cap,scalar_entry=v['scalar_entry'],call=v['tail_copy'],
             vector_mutation={**v['mutation'],'input':'64 bytes of FF','prefix_pcs':path},scalar_mutation=s['mutation'])
    write_json(out/'utf8-complete.json',rpt);return rpt


def run(image,core,out):
    out=Path(out); vector.run(image,core,out/'vector');scalar.run(image,core,out/'scalar')
    return finish(image,core,out,out/'vector',out/'scalar')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args();print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['main_instruction_bound'])
