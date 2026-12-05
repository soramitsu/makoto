"""Join normal Darwin stack guard execution to the guarded writer/UTF fixture progress proofs."""
import argparse
import json
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import linkage,signed,words
from macho import Image,require
from norito import sha,write_json
from release.acyclic_progress import compile_module,get_report
from release.writer_progress import extract,image_module

FIXTURES={'payload::byte_and_string_payloads', 'payload::option_result_and_field_boundaries',
          'payload::backpatch_nested_derived_fields', 'simdutf8::utf8_cross_word_and_bounded_tail'}


def run(image,core,out,*,bulk,utf8,vector,scalar,control,acyclic,normal,reload,unit):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    bulk,utf8,vector,scalar,control,acyclic,normal,reload,unit=[Path(p).resolve() for p in (bulk,utf8,vector,scalar,control,acyclic,normal,reload,unit)]
    paths=[out,bulk,utf8,vector,scalar,control,acyclic,normal,reload,unit]
    digest=sha(image.data)
    limits=get_report(bulk,'bulk-progress.json',digest)['entries']
    get_report(utf8,'utf8-complete.json',digest)
    normals=get_report(normal,'normal-guards.json',digest)
    guards={}
    imports=linkage(image)[0]
    for desc in normals['entries']:
        if desc['name'] not in FIXTURES:continue
        pc=desc['next_pc']-4;require(pc==desc['check']+20,'unexpected guard block length')
        word=int.from_bytes(image.read(pc,4),'little')
        fail=pc+4*signed((word>>5)%2**19,19)
        call=int.from_bytes(image.read(fail,4),'little')
        require(call>>26==37 and imports[fail+4*signed(call%2**26,26)]=='___stack_chk_fail','wrong guard failure target')
        guards[pc]={**desc,'word':word,'failure':fail}
    require(len(guards)==len(FIXTURES) and {r['name'] for r in guards.values()}==FIXTURES,'missing guarded entry')
    entries,rows,sites,utf_pc=extract(image,core,limits,callers=FIXTURES,guards=guards)
    extras=['def originals : Nat → Option Nat']+[f'  | {p} => some {r["word"]}' for p,r in sorted(guards.items())]+['  | _ => none',
            'def realProgram (p : Nat) := match originals p with',
            '  | none => linked p',
            '  | some w => decodeOp imageEnv lookupLimit p {lookup imageTable p with code := w}',
            'def cookieChecks : List Nat := '+str(sorted(guards)),
            'theorem exactBranches (p : Nat) (entry : (originals p).isSome) :',
            '    ∃ target, linked p = some (.go (p+4)) ∧ realProgram p = some (.choose (p+4) target) ∧ p ∈ cookieChecks := by',
            '  unfold originals at entry; split at entry']
    for p,r in sorted(guards.items()):extras.append(f'  · exact ⟨{r["failure"]},by decide +kernel,by decide +kernel,by decide +kernel⟩')
    extras.append('  · contradiction')
    compile_module(out,'WriterFixtureImage',image_module(entries,rows,sites,utf_pc,namespace='WriterFixtures',extra='\n'.join(extras)),paths)
    # The same weighted call tree is checked for the reduced control flow. Each
    # modified word below is transported back to its native conditional using
    # the kernel theorem for the six real guard instructions at that site.
    source=(HERE/'writer_progress.lean.inc').read_text().replace('import WriterImage','import WriterFixtureImage').replace('Norito.Release.WriterProgress','Norito.Release.WriterFixtures').replace('theorem allWritersReturn','theorem reducedReturn').split('end Norito.Release.WriterFixtures')[0]
    compile_module(out,'WriterFixtureRank',source+'end Norito.Release.WriterFixtures\n',paths)
    pre=['import WriterFixtureRank']+['import '+r['model'] for r in guards.values()]+[(HERE/'writer_progress_guards.lean.inc').read_text(),
        'namespace Norito.Release.WriterFixtures','open Norito.Release.Acyclic Norito.Release.Guards Norito.Release.GuardReload',
        'def normalPick (fallback : List Nat → Nat → Bool) (reloaded : Nat → Bool) (h : List Nat) (p : Nat) :=',
        '  if cookieChecks.contains p then reloaded p else fallback h p',
        'theorem joined (args : List Nat → Nat → UtfArgs) (pick : List Nat → Nat → Bool) (reloaded : Nat → Bool)',
        '    (normal : ∀ p ∈ cookieChecks, reloaded p = true) {pc cap} (incl : (pc,cap) ∈ entries) :',
        '    ∃ n, Returns realProgram (normalPick pick reloaded) (callee args) [] pc n ∧ n ≤ cap := by',
        '  obtain ⟨n,run,lim⟩ := reducedReturn args (normalPick pick reloaded) incl',
        '  refine ⟨n,transport ?_ run,lim⟩','  intro h p op atPC',
        '  cases info : originals p with','  | none => exact .inl (by simpa [realProgram,info] using atPC)',
        '  | some w =>','    obtain ⟨q,lift,actual,known⟩ := exactBranches p (by simp [info])',
        '    rw [lift] at atPC','    cases atPC','    exact .inr ⟨p+4,q,rfl,actual,by simpa [normalPick,known] using normal p known⟩',
        'def reloadResult (slide : W) (pc dst : Nat) (code : List Nat) (t : State) :=',
        '  ((decodeAll pc code).map (fun ops => (execute slide ops pc t).1 == dst)).getD false']
    for p,r in sorted(guards.items()):
        mod=r['model'];fname=r['theorems'][0];raw=(normal/(mod+'.lean')).read_text();require(sha(raw.encode())==r['sha256'],'guard theorem source changed')
        binder,rest=raw.split('theorem '+fname,1)[1].split(' :\n    observes',1)
        a=re.search(r'decodeAll (\d+) (guard\d+)',rest);require(a and int(a[1])==r['check'],'incorrect guard sequence identity')
        raw_words = words(image.read(r['check'], r['next_pc']-r['check']))
        opposite = raw_words[:-1]+[raw_words[-1]^1]
        pre += [f'theorem linkedCookie{p} : {a[2]} = {raw_words} := by decide +kernel',
                f'theorem reversedCheck{p} : decodeAll {r["check"]} {opposite} = none := by decide +kernel',
                f'theorem normal{p}'+binder+' :',f'    reloadResult slide {r["check"]} {r["next_pc"]} {a[2]} t = true := by',
                f'  obtain ⟨code,dec,ok,_⟩ := {fname} top slide s t fits beforeFP afterFP stable trace',
                '  simp [reloadResult,dec,ok]']
        r['code']=a[2];r['binders']=binder
    theorems=[]
    for p,r in sorted(guards.items()):
        record=next(e for e in entries if e['name']==r['name'])
        nm=f'fixture{record["start"]}Returns'
        theorems.append(nm)
        pre+=[f'theorem {nm}'+r['binders']+' (args : List Nat → Nat → UtfArgs) (pick : List Nat → Nat → Bool) :',
              '    ∃ n, Returns realProgram (normalPick pick (fun atPC =>',
              f'      if atPC = {p} then reloadResult slide {r["check"]} {r["next_pc"]} {r["code"]} t else true))',
              f'      (callee args) [] {record["start"]} n ∧ n ≤ {record["instruction_budget"]} := by',
              '  apply joined _ _ _ _ (by decide +kernel)', '  intro atPC _', '  split',
              f'  · exact normal{p} top slide s t fits beforeFP afterFP stable trace','  · rfl']
        record['theorem']='Norito.Release.WriterFixtures.'+nm
    pre+=['end Norito.Release.WriterFixtures','open Lean in','run_cmd do',
          '  for n in ['+','.join('``Norito.Release.WriterFixtures.'+n for n in theorems)+'] do',
          '    for a in ← collectAxioms n do',
          '      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"']
    pre+=['#print axioms Norito.Release.WriterFixtures.'+n for n in theorems]
    source_sha=compile_module(out,'WriterFixtures','\n'.join(pre)+'\n',paths)
    result={'image_sha256':digest,'entries':entries,'handoffs':sites,'guards':[{'branch':p,'failure':r['failure'],'normal':r['next_pc'],'prior_theorem':r['theorems'][0]} for p,r in guards.items()],
            'words':len(rows),'proof_sha256':source_sha,'domain':'normal handler return under each native guard theorem\'s stack layout, stable Darwin cookie, and concrete private-write trace; all other caller branches are arbitrary'}
    write_json(out/'writer-fixtures.json',result)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    keys=('bulk','utf8','vector','scalar','control','acyclic','normal','reload','unit')
    for key in ('image','core','out',*keys):
        parser.add_argument('--'+key,type=Path,required=True)
    a=parser.parse_args()
    r=run(Image(a.image),json.loads(a.core.read_bytes()),a.out,**{k:getattr(a,k) for k in keys})
    print(len(r['entries']),'normal guarded fixture returns')
