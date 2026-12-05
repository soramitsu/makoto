"""Discharge each whole-image canary predicate with its linked body and ABI proof."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.guard_indirect_normal import GROUPS


def run(flow, linked, guards, control, out):
    flow, linked, guards, control, out = (p.resolve() for p in (flow, linked, guards, control, out))
    out.mkdir(parents=True, exist_ok=True)
    cert = json.loads((flow / 'failure-flow.json').read_bytes())
    kernel = (flow / 'FailureExcluded.lean').read_bytes()
    require(sha(kernel) == cert['proof_sha256'], 'changed whole-image failure proof')
    bodies = json.loads((linked / 'linked-guards.json').read_bytes())
    require(bodies['flow_sha256'] == cert['proof_sha256'] and bodies['image_sha256'] == cert['image_sha256']
            and sha((linked / 'ProtectedNoFailure.lean').read_bytes()) == bodies['proof_sha256'],
            'different linked guard theorem')
    normal_bytes = (guards / 'normal/normal-guards.json').read_bytes()
    require(sha(normal_bytes) == cert['guard_contracts_sha256'], 'different guard proofs')
    normal = json.loads(normal_bytes)
    by_name = {r['name']:r for r in normal['entries']}
    reload = guards / 'reload'
    sites = json.loads((reload / 'reload.json').read_bytes())
    require(sites['image_sha256'] == normal['image_sha256'] == cert['image_sha256'], 'guard image mismatch')
    ordered = {r['name']:i for i,r in enumerate(sites['entries'])}
    jobs = []
    for kind, (_, file) in GROUPS.items():
        group = guards / kind
        r = json.loads((group / file).read_bytes())
        require(r['image_sha256'] == cert['image_sha256'], 'wrong write footprint image')
        for entry in r.get('updates',r.get('entries', [])):
            name = entry.get('routine',entry.get('name'))
            jobs.append((by_name[name], ordered[name], group))
    require({r['name'] for r,_,_ in jobs} == by_name.keys() and len(jobs) == len(by_name), 'missing guarded body')
    def bind(args):
        row, index, group = args
        path = [out, linked, flow, guards/'normal', group, group/'domains', group/'object',
                reload, guards/'final', control, PIN/'.lake/build/lib/lean']
        rn = row['model']
        require(sha((guards/'normal'/(rn+'.lean')).read_bytes()) == row['sha256'],'changed guard arguments')
        pc = row['check']
        src = ['import ProtectedNoFailure','import ' + rn, 'import Lean',
               'open Norito.Release.LinkedImage', 'open Lean Meta Elab Command in',
               'run_cmd liftTermElabM do']
        # Abstract over the original theorem's typed caller, write-trace and Darwin
        # hypotheses. The kernel unifies its actual conclusion with the linked guard.
        for label in row['theorems']:
            src += [f'  forallTelescope (← getConstInfo `{label}).type fun xs _ => do',
                    f'    let conclusion ← mkAppM `Norito.Release.LinkedImage.matched{index} #[mkAppN (mkConst `{label}) xs]',
                    '    let value ← mkLambdaFVars xs conclusion',
                    f'    addDecl (.thmDecl {{name := `admitted_{label}, levelParams := [], type := ← inferType value, value}})']
        names = ','.join('`admitted_'+s for s in row['theorems'])
        src += ['open Lean in','run_cmd do',f'  for th in [{names}] do',
                '    for ax in ← collectAxioms th do',
                '      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected proof dependency {ax}"']
        digest = compile_module(out, 'Admitted'+rn, '\n'.join(src)+'\n', path)
        return row['name'], {'check':pc, 'admitted_variants':len(row['theorems']), 'proof_sha256':digest}
    with ThreadPoolExecutor(max_workers=2) as pool:
        entries = dict(pool.map(bind,jobs))
    report = {'image_sha256': cert['image_sha256'], 'whole_image_proof_sha256': cert['proof_sha256'], 'linked_guard_proof_sha256': bodies['proof_sha256'],
              'entries':entries,'typed_variants':sum(row['admitted_variants'] for row in entries.values()),
              'domain':normal['assumptions'],
              'property':'every typed body and stable guard establishes the memory condition for its whole-image comparison step'}
    write_json(out/'failure-guard-contracts.json',report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ('flow','linked','guards','control','out'):
        parser.add_argument(k,type=Path)
    a=parser.parse_args()
    print(run(a.flow,a.linked,a.guards,a.control,a.out)['typed_variants'])
