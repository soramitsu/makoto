"""Compose every native return path of the public frame writers with its actual header, word and CRC callees."""

import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import frame_write
from core_expr import Terms, typename
from core_lrat import replay as replay_lrat
from flow import linkage, signed, words
from frame_kernel import audit_module
from prepared_frame import Word
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.checksum_domains import Writer, cases, lean
from release.frame_domains import Handoffs


class FrameWriter(Handoffs, Writer):
    def summarize_block(self, symbol, pc, code):
        address = self.image.address(symbol) + 4*pc
        self.visited.append(address)
        resume = super().summarize_block(symbol, pc, code)
        if resume is not None:
            # The existing distance lift decodes SUB/SUBS/CSEL/CMP/B.HS and
            # checks the live source, destination and count against the loans.
            require(self.copy and code[pc] == 0xcb0002a8 and
                    resume == pc+4+signed((code[pc+4] >> 5) % 2**19,19),
                    'unexpected summarized frame-writer branch')
            dest = self.op(self.out, '+', self.start)
            forward, backward = self.op(dest, '-', self.src), self.op(self.src, '-', dest)
            higher = self.op(dest, '>', self.src)
            distance = Word(self.terms.select(higher.term,forward.term,backward.term),
                            forward.sample if higher.sample else backward.sample)
            self.visited.extend(address + 4*j for j in range(1,5))
            require(self.branch(self.op(self.size,'<=',distance)), 'copy-distance branch witness')
        return resume

    def branch(self, condition):
        self.decisions.append((self.visited[-1], condition))
        return super().branch(condition)

    def call(self, dest):
        self.transfers.append((self.visited[-1], dest))
        return super().call(dest)


def bindings(terms, expr):
    """Retain just the SSA values contributing to this exported expression."""
    needed = set(re.findall(r'\bv\d+\b', expr))
    body = []
    for value, rhs in reversed(terms.lines):
        if value.name in needed:
            needed.update(re.findall(r'\bv\d+\b', rhs))
            body.append(f'  let {value.name} : {typename(value.width)} := {rhs}')
    return '\n'.join([*reversed(body), '  '+expr])


def sequence(items):
    return '['+','.join(items)+']'


def traces(image, core, name):
    symbols, ids = frame_write.bind(image, core)
    terms, paths = Terms(), {}
    for sample in cases(name):
        state = FrameWriter(image, ids, terms, name, sample)
        state.copy, state.observed = name == 'write_frame', set()
        state.externals, _ = linkage(image)
        state.names = {v:k for k,v in ids.items()}
        state.sites, state.memory = {}, {}
        state.visited, state.decisions, state.transfers = [], [], []
        _, facts = state.result(symbols[name])
        key = tuple((pc,bool(c.sample)) for pc,c in state.decisions)
        calls = tuple(state.transfers)
        row = (tuple((pc,c.term.name) for pc,c in state.decisions), facts.name, calls, len(state.visited))
        require(paths.setdefault(key,row) == row, 'ambiguous public frame execution')
    addr, raw = image.symbol(symbols[name])
    domain = state.conjunction(x.term for x in state.domain)
    return terms, addr, raw, ids, paths, domain.name, state.start.term.name, state.size.term.name


def run(image, core, out, header, control, crc, *, name='seal_frame', replay=None):
    out, header, control, crc = (p.resolve() for p in (out,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    require(name in ('seal_frame','write_frame'), 'unknown public writer')
    copy = name == 'write_frame'
    paths_module, module = ('WritePaths','WriteFrame') if copy else ('SealPaths','SealFrame')
    digest = sha(image.data)
    h = get_report(header,'header-progress.json',digest)
    c = get_report(crc,'progress.json',digest)
    t, start, raw, ids, paths, domain, offset, size = traces(image,core,name)
    require(h['entries']['frame::write_header']['pc'] == ids['write_header'] and c['address'] == ids['crc']
            and c['helper'] == '_mk_crc64_xz_copy', 'wrong seal-frame callee')
    require(sha((header/'HeaderProgress.lean').read_bytes()) == h['proof_sha256']
            and sha((crc/'Crc64Progress.lean').read_bytes()) == c['obligation_sha256'],
            'stale seal-frame callee proof')
    for label in ('Plain', 'Padded'):
        folder = header / label
        expected = h['guard_proofs'][label]
        require(set(expected) == {f'HeaderGuards{label}.lean', 'problem.cnf', 'refutation.lrat'}
                and all(sha((folder / name).read_bytes()) == value for name, value in expected.items()),
                'header guard source or LRAT evidence changed')
        replay_lrat(folder / 'problem.cnf', folder / 'refutation.lrat')
    deps = [out,header,header/'Plain',header/'Padded',control,crc]
    args, bind = ' '.join(t.vars), t.binders()
    extra, ex = '(hdr schemaHdr : BitVec 64) (schemaValue : BitVec 128)', 'hdr schemaHdr schemaValue'
    bind_all, args_all = bind+' '+extra, args+' '+ex
    header_args = f'hdr schemaHdr out schema schemaValue cap layout (offset {args}) (size {args})'
    prefix = ['import HeaderGuardsPlain','import HeaderGuardsPadded','import Lean','import Std.Tactic.BVDecide',
              f'namespace {paths_module}','set_option linter.unusedVariables false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 4000000']
    def definition(name, typ, expr):
        return f'def {name} {bind} : {typ} :=\n'+bindings(t,expr)

    defs = [definition('valid','Bool',domain),definition('offset','BitVec 64',offset),definition('size','BitVec 64',size)]
    prefixes, evidence, branches = [], [], []
    records = []
    for i,(fixed,(decision,facts,calls,steps)) in enumerate(paths.items()):
        actual = sequence(f'({pc},{v})' for pc,v in decision)
        chosen = sequence(f'({pc},{str(b).lower()})' for pc,b in fixed)
        targets = sequence(f'({pc},{dest})' for pc,dest in calls)
        defs += [definition(f'guards{i}','List (Nat × Bool)',actual),
                 f'def fixed{i} : List (Nat × Bool) := {chosen}',
                 definition(f'facts{i}','Bool',facts)]
        reached = any(dst == ids['write_header'] for _,dst in calls)
        condition = f'(guards{i} {args} = fixed{i} ∧ facts{i} {args} = true'
        if reached:
            condition += f' ∧ (HeaderGuardsPlain.valid {header_args} = true ∨ HeaderGuardsPadded.valid {header_args} = true)'
        branches.append(condition+')')
        prefixes += [f'guards{i}',f'fixed{i}',f'facts{i}']
        evidence.append((i,calls,targets,steps,reached))
        records.append({'caller_steps':steps,'guards':list(fixed),'calls':list(calls)})
    disjunction = ' ∨\n  '.join(branches)
    simple = ','.join(['valid','offset','size',*prefixes,'HeaderGuardsPlain.valid','HeaderGuardsPadded.valid'])
    stmt = [f'theorem partition {bind_all} (h : valid {args} = true) :\n  {disjunction} := by',
            *([f'  have distance := Norito.SliceDistance.word_distance out cap src srcLen (offset {args}) n'] if copy else []),
            f'  simp only [{simple}, List.cons.injEq, Prod.mk.injEq, eq_self, true_and, and_true] at *',
            '  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})',
            f'end {paths_module}',f'namespace {paths_module}.Audit',(HERE.parent/'core_axioms.lean.inc').read_text(),f'run_cmd checkCoreAxioms `{paths_module}.partition true',f'end {paths_module}.Audit']
    loans = out/'arguments'
    if copy:
        audit_module(loans,'SliceDistance')
        prefix.insert(0,'import audit.Norito.SliceDistance')
    lean(loans,paths_module,'\n'.join(prefix+defs+stmt)+'\n',sat=True,paths=deps,previous=replay.resolve() if replay else None)
    sites = sorted({call for _,calls,*_ in evidence for call in calls})
    kinds = {addr:k for k,addr in ids.items() if k in ('crc','write_header','write_word')}
    require(len(sites)==3 and {dst for _,dst in sites} == kinds.keys(), 'incomplete seal frame call set')
    src = [f'import {paths_module}','import Crc64Progress','import HeaderProgress','import Lean',
           f'namespace {module}',f'open {paths_module}','set_option linter.unusedVariables false',
           'set_option maxRecDepth 65536','set_option maxHeartbeats 0',
           (HERE/'frame_seal_progress.lean.inc').read_text(),
           f'def start := {start}', f'def raw : Array Nat := #{words(raw)}',
           f'def env : Norito.Native.Flow.Env := ⟨#{sorted(kinds)},#[],#[],#[]⟩',
           f'def Child {bind_all} (site : Nat × Nat) : Prop :=']
    for pc,dest in sites:
        prop = {'crc':'propositionOf Norito.Release.Crc64Progress.helperReturns',
                'write_header':'HeaderDone '+header_args,'write_word':'HeaderProgress.WordReturns'}[kinds[dest]]
        src += [f'  if site = ({pc},{dest}) then {prop} else']
    src += ['  False']
    constructors = []
    for i,calls,targets,steps,reached in evidence:
        constructors.append(f'  | p{i} (walk : trace env start raw {steps} start (guards{i} {args}) = some {targets})\n'
                            f'      (abi : facts{i} {args} = true) (children : ∀ site ∈ ({targets} : List (Nat × Nat)), Child {args_all} site) : Done {args_all}')
        src += [f'theorem fixedWalk{i} : trace env start raw {steps} start fixed{i} = some {targets} := by decide +kernel']
    src += [f'inductive Done {bind_all} : Prop where',*constructors,
            f'theorem nativeReturns {bind_all} (h : valid {args} = true) : Done {args_all} := by',
            f'  rcases partition {args_all} h with '+' | '.join(['path']*len(evidence))]
    for i,calls,targets,steps,reached in evidence:
        src += [f'  · obtain ⟨walk,abi'+(',header⟩' if reached else '⟩')+' := path',
                f'    apply Done.p{i} (by simpa only [walk] using fixedWalk{i}) abi','    intro site mem']
        if not calls:
            src += ['    simp at mem']
            continue
        src += ['    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
                '    rcases mem with '+' | '.join(['rfl']*len(calls))]
        for pc,dst in calls:
            src += ['    · simp only [Child, Prod.mk.injEq, Nat.reduceEqDiff, and_self, if_true, if_false]']
            if kinds[dst]=='crc':
                src += ['      exact Norito.Release.Crc64Progress.helperReturns']
            elif kinds[dst]=='write_word':
                src += ['      exact HeaderProgress.calleeReturns']
            else:
                src += ['      rcases header with hp | hp']
                for label,side in [('Plain','inl'),('Padded','inr')]:
                    src += [f'      · obtain ⟨run,word⟩ := HeaderProgress.{label}.entryReturns {header_args} hp',
                            f'        exact ⟨_,_,_,Or.{side} run,word⟩']
    pc,dst = next(s for s in sites if kinds[s[1]]=='crc')
    i,_,_,steps,_ = next(x for x in evidence if (pc,dst) in x[1])
    src += [f'theorem crcSelfEdgeRejected : trace env start (raw.set! {(pc-start)//4} 0x14000000) {steps} start fixed{i} = none := by decide +kernel',
            f'end {module}',f'open {paths_module}.Audit','open Lean in','run_cmd do',
            '  let mut deps := #[`propext,`Quot.sound,`Classical.choice]',
            f'  for n in [``{paths_module}.partition,``HeaderGuardsPlain.guards,``HeaderGuardsPadded.guards] do',
            '    checkCoreAxioms n true',
            '    deps := deps ++ (← collectAxioms n)',
            f'  for ax in ← collectAxioms ``{module}.nativeReturns do',
            '    unless deps.contains ax do throwError "unexpected axiom {ax}"',
            f'  checkCoreAxioms ``{module}.crcSelfEdgeRejected false',
            f'#print axioms {module}.nativeReturns']
    proof = compile_module(out,module,'\n'.join(src)+'\n',[*deps,loans])
    result = {'image_sha256':digest,'entry':'frame::'+name,'pc':start,'theorem':module+'.nativeReturns',
              'paths':records,'proof_sha256':proof,'partition_sha256':sha((loans/(paths_module+'.lean')).read_bytes()),
              'domain':'valid disjoint Darwin loans, legal Layout, private stack, returning libc and AArch64 PMULL'}
    write_json(out/('frame-write-progress.json' if copy else 'frame-seal-progress.json'),result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out','header','control','crc'):
        cli.add_argument(k,type=Path)
    cli.add_argument('--entry',choices=('seal_frame','write_frame'),default='seal_frame')
    cli.add_argument('--replay-arguments',type=Path)
    a=cli.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.header,a.control,a.crc,name=a.entry,replay=a.replay_arguments)['entry'])
