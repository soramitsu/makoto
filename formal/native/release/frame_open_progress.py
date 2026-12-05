"""Compose the real open_frame branches, positive byte-padding loop, header call and CRC return."""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import frame_read
from core_expr import Terms, boolean
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.checksum_domains import Reader, cases, lean
from release.control_bounds import successors
from release.frame_domains import Handoffs


class OpenReader(Handoffs, Reader):
    pass


def domain_proof(image, core, out, replay):
    symbols,ids = frame_read.bind(image,core)
    start,raw = image.symbol(symbols['open_frame'])
    inspected = 'inspect_header_bounded' if 'inspect_header_bounded' in ids else 'inspect_header'
    t = Terms()
    cover, holds = boolean(False), boolean(True)
    sites, crc = {}, set()
    for sample in cases('open_frame'):
        st = OpenReader(image, ids, t, 'open_frame', sample)
        st.externals, _ = linkage(image)
        st.copy, st.observed, st.sites, st.memory = False, crc, sites, {}
        st.names = {addr:name for name,addr in ids.items()}
        path, result, domain = st.result(symbols['open_frame'])
        cover = t.either(cover,path)
        holds = t.both(holds,t.either(t.no(path),result))
    require(len(sites)==len(crc)==1 and next(iter(sites.values()))[0]==inspected, 'unexpected reader handoffs')
    claim = t.either(t.no(domain),t.both(cover,holds))
    tactic = 'bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})'
    proof = ('import Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n'
             'set_option maxHeartbeats 4000000\nset_option linter.unusedVariables false\n'
             + t.theorem('openReaderLoans',claim,tactic)
             + 'namespace OpenReaderAudit\n' + (HERE.parent/'core_axioms.lean.inc').read_text() + '\nrun_cmd checkCoreAxioms `openReaderLoans true\nend OpenReaderAudit\n')
    lean(out,'OpenReaderLoans',proof,sat=True,previous=replay.resolve() if replay else None)
    return start,words(raw),inspected,ids[inspected],ids['crc'],next(iter(sites)),next(iter(crc))


def run(image, core, out, control, crc, replay=None):
    out, control, crc = (p.resolve() for p in (out,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest = sha(image.data)
    ranks = get_report(control,'bounds.json',digest)['transitive']
    crc_result = get_report(crc,'progress.json',digest)
    require(sha((control/'Transitive.lean').read_bytes())==ranks['source_sha256'] and
            sha((crc/'Crc64Progress.lean').read_bytes())==crc_result['obligation_sha256'],'stale native reader callees')
    loans = out/'arguments'
    start,raw,inspected,header,helper,hpc,cpc = domain_proof(image,core,loans,replay)
    imports,probes = linkage(image)
    require(helper==crc_result['address'] and crc_result['helper']=='_mk_crc64_xz_copy','wrong reader CRC target')
    head, = [start+4*i for i,w in enumerate(raw) if w in (0x3840150a,0x3840152a)]
    br = raw[(head-start)//4+1]
    exits = (head+16,head+4+4*signed((br>>5)%2**19,19))
    cap = ranks['entry_bounds']['frame::'+inspected]
    prefix = ['import Transitive','import Crc64Progress','import OpenReaderLoans','import Lean',
              'namespace OpenFrame','set_option maxRecDepth 65536','set_option maxHeartbeats 0',
              f'def start := {start}',f'def head := {head}',f'def raw : Array Nat := #{raw}',
              f'def env : Norito.Native.Flow.Env := ⟨#[{header},{helper}],#[],#[],#[]⟩']
    template = (HERE/'frame_open_progress.lean.inc').read_text()
    models, conclusion = template.split('inductive Event where')
    prefix += [(HERE/'scan_bytes.lean.inc').read_text(),models,'def Loans := claimOf openReaderLoans',
               'def HeaderReturns := ∀ picks, Norito.Release.Bounds.runs',
               f'  (Norito.Release.Bounds.program _root_.env false imageTable) picks {cap} [{header}] = true',
               f'theorem headerReturns : HeaderReturns := entryFinishes {header} {cap} (by decide +kernel)',
               f'def Child (pc dest : Nat) := ((pc = {hpc} ∧ dest = {header} ∧ HeaderReturns) ∨',
               f'  (pc = {cpc} ∧ dest = {helper} ∧ claimOf Norito.Release.Crc64Progress.helperReturns)) ∧ Loans',
               'inductive Event where'+conclusion]
    edges, modes, called = {}, {}, {}
    for i,w in enumerate(raw):
        pc = start + 4*i
        if head < pc < head+16:
            continue
        if pc == head:
            modes[pc],edges[pc] = 'padding', exits
            continue
        kind,kids = successors(pc,w,imports,probes,set(image.starts),None)
        if kind == 'call':
            child,after = kids
            require((pc,child) in ((hpc,header),(cpc,helper)),'unproved open frame BL')
            called[pc] = child
            kids = (after,)
        require(kind in ('return','next','choose','call'),'unexpected open frame exit')
        modes[pc], edges[pc] = kind,kids
    require(all(q in edges for kids in edges.values() for q in kids) and set(called)=={hpc,cpc},'unmodeled reader edge')
    for pc in TopologicalSorter(edges).static_order():
        op, kids = modes[pc], edges[pc]
        args = ['(by decide +kernel)']
        if op == 'padding':
            args += ['(ByteScan.scanned 2 4 (by decide))','openReaderLoans']
        if op == 'call':
            d = called[pc]
            args += ['⟨Or.inl ⟨rfl,rfl,headerReturns⟩,openReaderLoans⟩' if d==header else
                     '⟨Or.inr ⟨rfl,rfl,Norito.Release.Crc64Progress.helperReturns⟩,openReaderLoans⟩']
            args0 = [pc,d,*kids]
        else:
            args0 = [pc,*kids]
        args += [f'p{q}' for q in kids]
        tag = {'return':'ret','next':'go'}.get(op,op)
        prefix.append(f'theorem p{pc} : Done {pc} := .{tag} '+' '.join([*map(str,args0),*args]))
    counter = 9 if raw[(head-start)//4]==0x3840150a else 8
    prefix += [f'theorem nativeReturns : Done start ∧ Loans := ⟨p{start},openReaderLoans⟩',
               f'theorem frozenCountRejected : paddingShape (raw.set! {(head-start)//4+2} {0xf1000000+33*counter}) start head = none := by decide +kernel',
               'end OpenFrame','open OpenReaderAudit','open Lean in','run_cmd do',
               '  checkCoreAxioms ``openReaderLoans true',
               '  let deps := (← collectAxioms ``openReaderLoans) ++ #[`propext,`Quot.sound,`Classical.choice]',
               '  for ax in ← collectAxioms ``OpenFrame.nativeReturns do',
               '    unless deps.contains ax do throwError "unexpected dependency {ax}"',
               '  checkCoreAxioms ``OpenFrame.frozenCountRejected false','#print axioms OpenFrame.nativeReturns']
    proof = compile_module(out,'OpenFrame','\n'.join(prefix)+'\n',[out,loans,control,crc])
    result = {'image_sha256':digest,'entry':'frame::open_frame','pc':start,'proof_sha256':proof,'words':len(raw),
              'padding':{'head':head,'all_zero':exits[0],'nonzero':exits[1],'bound':'4 * padding length'},
              'calls':called,'callee_header_bound':cap,
              'arguments':{n:sha((loans/n).read_bytes()) for n in ('OpenReaderLoans.lean','problem.cnf','refutation.lrat')},
              'domain':'typed nonwrapping input and schema, private stack, disjoint result, terminating Darwin ABI helpers'}
    write_json(out/'frame-open-progress.json',result)
    return result


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out','control','crc'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--replay-arguments',type=Path)
    a=cli.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.control,a.crc,a.replay_arguments)['entry'])
