"""Prove the linked literal parser returns through its tag scan, CRC16 and UTF-8 validation."""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import linkage, signed, words
from literal_io import bind, generate, mutation_controls
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module,get_report
from release.checksum_domains import lean
from release.control_bounds import successors


def run(image, core, out, utf8, crc, control, *, replay=None, vector=None, scalar=None):
    out,utf8,crc,control=(p.resolve() for p in (out,utf8,crc,control))
    out.mkdir(parents=True,exist_ok=True)
    u=get_report(utf8,'utf8-complete.json',sha(image.data))
    c=get_report(crc,'progress.json',sha(image.data))
    symbol,ids=bind(image,core)
    imports,probes=linkage(image)
    require(sha((utf8/'Utf8Complete.lean').read_bytes())==u['source_sha256'] and ids['utf']==u['start']
            and sha((crc/'Crc16Progress.lean').read_bytes())==c['obligation_sha256'] and
            ids['crc']==c['entries']['literal::prefix_crc']['address'],'wrong literal parse callee')
    entry=symbol['parse'];start,body=image.symbol(entry);raw=words(body)
    src,seen,variants=generate(image,entry,ids,imports,'parse')
    loans=out/'arguments'
    lean(loans,'ParseArguments','import Lean\nimport Std.Tactic.BVDecide\nnamespace ParseArguments\n'
         'set_option maxRecDepth 65536\nset_option maxHeartbeats 4000000\nset_option linter.unusedVariables false\n'
         +src+(HERE.parent/'core_axioms.lean.inc').read_text()+'\nrun_cmd checkCoreAxioms `ParseArguments.literalCase true\nend ParseArguments\n',
         sat=True,previous=replay.resolve() if replay else None)
    head,=[start+4*i for i,w in enumerate(raw) if w in (0x3840154c,0x3840156c)]
    j=(head-start)//4; count=10 if raw[j]==0x3840156c else 11
    mismatch=head+12+4*signed((raw[j+3]>>5)%2**19,19)
    edges,kinds,sites={},{},{}
    for i,w in enumerate(raw):
        pc=start+4*i
        if head<pc<head+24:
            continue
        if pc==head:
            kind,kids='compare',(head+24,mismatch)
        else:
            kind,kids=successors(pc,w,imports,probes,set(image.starts),None)
        if kind=='call':
            dest,next_pc=kids
            require(dest in (ids['utf'],ids['crc']),'unproved literal parse target')
            sites[pc]=dest;kids=(next_pc,)
        require(kind in ('return','next','choose','call','compare'),'unexpected parse exit')
        kinds[pc],edges[pc]=kind,kids
    require(len(sites)==2 and set(sites.values())=={ids['utf'],ids['crc']} and
            all(q in edges for qs in edges.values() for q in qs),'unknown literal parse transfer')
    utf_site,= [pc for pc,dest in sites.items() if dest==ids['utf']]
    crc_site,= [pc for pc,dest in sites.items() if dest==ids['crc']]
    generate_proof=['import ParseArguments','import Utf8Complete','import Crc16Progress','import ControlBounds','import Lean',
                    'namespace ParseProgress','open Norito.Release.Bounds Norito.Native.Flow','set_option maxRecDepth 65536',
                    'set_option maxHeartbeats 0','def claimOf {p : Prop} (_ : p) := p',
                    # The checked callee theorem is universally quantified; the symbolic caller theorem
                    # proves that the arguments carried in its registers satisfy those preconditions.
                    'def Loans := claimOf ParseArguments.literalCase',
                    'def UTF := claimOf Norito.Release.Utf8Progress.validatorTerminates',
                    'def CRC := claimOf Norito.Release.Crc16.prefixReturns',
                    f'def Child (p d : Nat) := ((p = {utf_site} ∧ d = {ids["utf"]} ∧ UTF) ∨',
                    f'  (p = {crc_site} ∧ d = {ids["crc"]} ∧ CRC)) ∧ Loans',
                    f'def raw : Array Nat := #{raw}',f'def start := {start}',f'def head := {head}',
                    f'def env : Env := ⟨#[{ids["utf"]},{ids["crc"]}],#[],#[],#[]⟩',
                    (HERE/'scan_bytes.lean.inc').read_text(),(HERE/'literal_parse_progress.lean.inc').read_text()]
    for pc in TopologicalSorter(edges).static_order():
        kind,qs=kinds[pc],edges[pc]
        ops=[pc,*qs];facts=['(by decide +kernel)']
        if kind=='call':
            ops=[pc,sites[pc],*qs]
            child=('Or.inl ⟨rfl,rfl,Norito.Release.Utf8Progress.validatorTerminates⟩' if pc==utf_site else
                   'Or.inr ⟨rfl,rfl,Norito.Release.Crc16.prefixReturns⟩')
            facts+=['⟨'+child+',ParseArguments.literalCase⟩']
        if kind=='compare':facts+=['compared','ParseArguments.literalCase']
        facts.extend(f'p{q}' for q in qs)
        tag={'next':'go','return':'ret'}.get(kind,kind)
        generate_proof.append(f'theorem p{pc} : Done {pc} := .{tag} '+' '.join([*map(str,ops),*facts]))
    generate_proof += [f'theorem nativeReturns : Done start ∧ Loans := ⟨p{start},ParseArguments.literalCase⟩',
                       f'theorem frozenCountRejected : matchShape (raw.set! {j+4} {0xf1000000+33*count}) start head = none := by decide +kernel',
                       'end ParseProgress','open Lean in','run_cmd do',
                       '  ParseArguments.checkCoreAxioms ``ParseArguments.literalCase true',
                       '  let deps := (← collectAxioms ``ParseArguments.literalCase) ++ #[`propext,`Classical.choice,`Quot.sound]',
                       '  for ax in ← collectAxioms ``ParseProgress.nativeReturns do',
                       '    unless deps.contains ax do throwError "unexpected axiom {ax}"',
                       '  ParseArguments.checkCoreAxioms ``ParseProgress.frozenCountRejected false','#print axioms ParseProgress.nativeReturns']
    paths=[out,loans,utf8,(vector or utf8/'vector').resolve(),(scalar or utf8/'scalar').resolve(),crc,control]
    proof=compile_module(out,'ParseProgress','\n'.join(generate_proof)+'\n',paths)
    result={'image_sha256':sha(image.data),'entry':'literal::parse','pc':start,'words':len(raw),'reached_words':seen,
            'paths':variants,'tag_compare_head':head,'tag_compare_bound':'6 * tag length','calls':sites,'proof_sha256':proof,
            'arguments':{n:sha((loans/n).read_bytes()) for n in ('ParseArguments.lean','problem.cnf','refutation.lrat')},
            'mutation_controls':mutation_controls(image,entry,ids,imports,'parse')+1,
            'domain':'typed immutable tag and candidate, disjoint writable result, valid nonwrapping loans and private Darwin stack'}
    write_json(out/'literal-parse-progress.json',result)
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out','utf8','crc','control'):
        cli.add_argument(k,type=Path)
    for k in ('replay','vector','scalar'):cli.add_argument('--'+k,type=Path)
    a=cli.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.utf8,a.crc,a.control,replay=a.replay,vector=a.vector,scalar=a.scalar)['entry'])
