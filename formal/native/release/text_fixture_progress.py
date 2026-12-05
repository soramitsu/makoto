"""Compose the private Text fixture's zeroing loop, four native calls and checked stack-guard return."""

import argparse
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_verify import FORMAL
from flow import linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.control_bounds import successors
from release.text_fixture_domains import TEXT, UTF, WRITE


def run(image, core, out, *, empty, bulk, utf8, control, guards, vector=None, scalar=None):
    out, empty, bulk, utf8, control, guards = [p.resolve() for p in (out, empty, bulk, utf8, control, guards)]
    out.mkdir(parents=True, exist_ok=True)
    digest = sha(image.data)
    zeroing = get_report(empty, 'empty-progress.json', digest)
    writers = get_report(bulk, 'bulk-progress.json', digest)
    writer = writers['entries'][WRITE]
    validator = get_report(utf8, 'utf8-complete.json', digest)
    require(zeroing['proof_sha256'] == sha((empty/'EmptyProgress.lean').read_bytes())
            and writers['proof_sha256'] == sha((bulk/'BulkEntries.lean').read_bytes())
            and validator['source_sha256'] == sha((utf8/'Utf8Complete.lean').read_bytes()),
            'changed Text fixture dependency')
    directory = guards/'text/domains'
    loans = get_report(directory, 'domains.json', digest)
    require(loans['source_sha256'] == sha((directory/'TextFixtureDomains.lean').read_bytes()),
            'changed native Text handoff proofs')
    normal, = [e for e in get_report(guards/'normal','normal-guards.json',digest)['entries'] if e['name']==TEXT]
    reload, = [e for e in get_report(guards/'reload','reload.json',digest)['entries'] if e['name']==TEXT]
    module = normal['model']
    normal_source = (guards/'normal'/(module+'.lean')).read_text()
    require(sha(normal_source.encode()) == normal['sha256'], 'changed normal guard theorem')
    names = {'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):r for i,r in image.core_entries(core).items()}
    base, raw = names[TEXT]
    require(writer['pc'] == names[WRITE][0] and validator['start'] == names[UTF][0], 'foreign text callee')
    opcodes = words(raw)
    guard_next, guard_failure = normal['next_pc'], reload['fail']
    guard_branch = guard_next-4
    require(reload['start']==base and normal['check']==reload['reload']==guard_branch-20 and reload['next_pc']==guard_next,
            'unmatched Text stack guard')
    imports, probes = linkage(image)
    calls = {s['pc']:s for s in loans['sites'] if s['caller']==TEXT}
    require(len(calls)==4, 'incomplete Text fixture loan domains')
    cfg = ','.join(literal(sorted(s)) for s in ([names[UTF][0],names[WRITE][0]],imports,
                         [p for p,n in imports.items() if n in ('_exit','___stack_chk_fail')], probes))
    paths = [out, empty, bulk, utf8, vector or utf8/'vector', scalar or utf8/'scalar', control, guards/'normal',guards/'reload',
             guards/'text',guards/'text/object',directory, guards/'final', FORMAL/'.lake/build/lib/lean']
    code = ['import Utf8Complete','import EmptyProgress','import BulkEntries','import TextFixtureDomains',
            'import '+module,'import Lean','namespace TextFixtureProgress','open Norito.Native.Flow Norito.Release.Bounds',
            'open Norito.Release.Utf8Progress Norito.Release.Guards Norito.Release.GuardReload',
            'set_option maxRecDepth 64000','set_option maxHeartbeats 4000000','set_option linter.unusedVariables false',
            f'def base := {base}',f'def code : Array Nat := #{opcodes}',f'def cfg : Env := ⟨{cfg}⟩',
            f'def guardBranch := {guard_branch}', f'def guardNext := {guard_next}', f'def guardFail := {guard_failure}',
            (HERE/'text_fixture_progress.lean.inc').read_text(), 'def Child (p dest cap : Nat) : Prop :=']
    call_proofs, budgets = [], {}
    for pc,rec in sorted(calls.items()):
        target=rec['target']
        if rec['callee']==UTF:
            require((rec['start'],rec['end'],rec['bytes'])==(0,2,2),'unexpected validator bounds')
            cap=580
            pred = (f'discharged (@site{pc}) ∧ discharged (@utf{pc}) ∧ ∀ pick fresh bytes, ∃ q n r, '
                    f'entry 0 2 2 = some q ∧ Run decodedTable nativeCost 84 pick fresh bytes q (entryCount 0 2 2) n r ∧ 19+n ≤ {cap}')
            body = [f'  refine ⟨@site{pc},@utf{pc},?_⟩','  intro pick fresh bytes',
                    '  exact validatorTerminates 0 2 2 (by decide) pick fresh bytes']
        else:
            require(rec['callee']==WRITE and rec['used']==2 and rec['layout']==1, 'unexpected Text writer loan')
            cap=writer['instruction_bound_including_ret']
            pred = f'discharged (@site{pc}) ∧ BulkEntries.FinishAt {target} {cap}'
            body = [f'  exact ⟨@site{pc},BulkEntries.named {target} {cap} (by decide +kernel)⟩']
        budgets[pc]=cap
        code += [f'  if p = {pc} ∧ dest = {target} ∧ cap = {cap} then ({pred}) else']
        call_proofs += [f'theorem child{pc} : Child {pc} {target} {cap} := by',
                        '  simp only [Child, Nat.reduceEqDiff, eq_self, and_self, and_false, false_and, if_true, if_false]',*body]
    code += ['  False','set_option linter.unusedSimpArgs false in\nsection',*call_proofs,'end']
    nodes = []
    @cache
    def visit(p):
        require(base <= p < base+len(raw) and (p-base)%4==0, 'Text fixture PC outside routine')
        child=[]
        if p==base+84:
            kind='zeroed'; deps=(base+120,); fixed=7163
        elif p==guard_branch:
            kind, branches=successors(p,opcodes[(p-base)//4],imports,probes,image.starts,None)
            require(kind=='choose' and branches==(guard_next,guard_failure),'changed normal guard branch')
            kind='guardPassed';deps=(guard_next,); fixed=1
        else:
            kind,deps=successors(p,opcodes[(p-base)//4],imports,probes,image.starts,None)
            require(not base+84 < p < base+120 and kind!='stop','unqualified loop entry or abort')
            fixed=1
            if kind=='call':
                target,resume=deps
                require(p in calls and calls[p]['target']==target, 'unqualified fixture call')
                deps=(resume,);fixed+=budgets[p];child=[f'child{p}']
        cap=fixed+max((visit(q) for q in deps),default=0)
        ctor={'choose':'branch','return':'ret'}.get(kind,kind)
        args=['fill'] if kind=='zeroed' else ['(by decide +kernel)']
        if kind=='guardPassed':args.append('cert')
        args.extend(child)
        args.extend(f'(node{q} cert)' for q in deps)
        nodes.append((p, f'theorem node{p} {{confirmed : Prop}} (cert : confirmed) : Returns Child confirmed {p} {cap} := '
                         f'.{ctor} '+' '.join(args)))
        return cap
    cap=visit(base)
    require(set(calls) <= {p for p,_ in nodes}, 'unvisited native Text call')
    code.extend(s for _,s in nodes)
    cert, = normal['theorems']
    # Use exactly the previously proved top, byte trace, FP and guard hypotheses.
    statement = normal_source.split('theorem '+cert+' ',1)[1].split(' := by',1)[0]
    binders, observed = statement.rsplit(' :\n    observes ',1)
    observed = 'observes '+observed
    code += [f'theorem nativeReturns {binders} :',f'    Returns Child ({observed}) {base} {cap} ∧',
             '    discharged (@textFixture) ∧ discharged (@fixtureInitialized) ∧ discharged (@memcpyCopiesZero) :=',
             f'  ⟨node{base} ({cert} top result slide s t fits beforeFP afterFP stable trace), '
             '@textFixture,@fixtureInitialized,@memcpyCopiesZero⟩','end TextFixtureProgress','open Lean in',
             'run_cmd do','  for n in [``TextFixtureProgress.nativeReturns, ``TextFixtureProgress.stuckFill] do',
             '    for ax in ← collectAxioms n do',
             '      unless [``propext,``Quot.sound,``Classical.choice].contains ax do throwError "unexpected axiom {ax}"',
             '#print axioms TextFixtureProgress.nativeReturns']
    proof = compile_module(out,'TextFixtureProgress','\n'.join(code)+'\n',paths)
    report = {'entry':TEXT,'pc':base,'image_sha256':digest,'proof_sha256':proof,'machine_sha256':sha(raw),
              'olean_sha256':sha((out/'TextFixtureProgress.olean').read_bytes()),'whole_instruction_bound':cap,
              'initialization_instructions':7163,'calls':list(calls.values()),'guard':normal,
              'mutation':{'pc':base+112,'replacement':0xb100014a},'theorem':'TextFixtureProgress.nativeReturns',
              'domain':'Private 131200-byte frame and callee stacks, stable Darwin canary, valid Darwin probe and memcpy semantics.'}
    write_json(out/'text-fixture-progress.json',report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ('image','core','out','empty','bulk','utf8','control','guards'):
        parser.add_argument(field,type=Path)
    parser.add_argument('--vector', type=Path)
    parser.add_argument('--scalar', type=Path)
    a=parser.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,empty=a.empty,bulk=a.bulk,utf8=a.utf8,
              control=a.control,guards=a.guards,vector=a.vector,scalar=a.scalar)['whole_instruction_bound'])
