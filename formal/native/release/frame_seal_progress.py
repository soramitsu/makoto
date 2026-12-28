"""Compose every native return path of the public frame reader and writers with its actual header, word and CRC callees."""

import argparse
from itertools import product
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import frame_read
import frame_closed
import field_marks
from frame_closed import scalar
from utf8 import Routine
import frame_write
from core_expr import Terms, boolean, typename
from core_binding import replay as replay_lrat, audit_module, encoded, run_checker
from flow import linkage, signed, words
from prepared_frame import Stack, Word
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report, scan_claims
from release.checksum_domains import HELPER, Sites, Reader, Writer, cases, lean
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


class OpenReader(Handoffs, Reader):
    pass


def reader_loans(image, core):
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
    theorem = t.theorem('openReaderLoans',claim,tactic)
    return start, raw, inspected, ids[inspected], ids['crc'], next(iter(sites)), next(iter(crc)), theorem


def open_frame(image, core, out, control, crc, replay=None):
    """Prove the frame reader returns through its header, padding scan and checksum call."""
    out, control, crc = (p.resolve() for p in (out,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest = sha(image.data)
    ranks = get_report(control,'bounds.json',digest)['transitive']
    crc_result = get_report(crc,'progress.json',digest)
    require(sha((control/'Transitive.lean').read_bytes()) == ranks['source_sha256'] and
            sha((crc/'Crc64Progress.lean').read_bytes()) == crc_result['obligation_sha256'],'stale native reader callees')
    start, body, inspected, header, helper, hpc, cpc, theorem = reader_loans(image,core)
    require(helper == crc_result['address'] and crc_result['helper'] == '_mk_crc64_xz_copy','wrong reader CRC target')
    cap = ranks['entry_bounds']['frame::'+inspected]
    args, program, head, calls, nonzero = scan_claims(
        image,start,body,theorem,mode='frame',header=header,helper=helper,header_site=hpc,helper_site=cpc,bound=cap)
    loans = out/'arguments'
    lean(loans,'OpenReaderLoans',args,sat=True,previous=replay.resolve() if replay else None)
    proof = compile_module(out,'OpenFrame',program,[out,loans,control,crc])
    result = dict(image_sha256=digest,entry='frame::open_frame',pc=start,proof_sha256=proof,words=len(body)//4,
                  padding=dict(head=head,all_zero=head+16,nonzero=nonzero,bound='4 * padding length'),
                  calls=dict(calls),callee_header_bound=cap,
                  arguments={n:sha((loans/n).read_bytes()) for n in ('OpenReaderLoans.lean','problem.cnf','refutation.lrat')},
                  domain='typed nonwrapping input and schema, private stack, disjoint result, terminating Darwin ABI helpers')
    write_json(out/'frame-open-progress.json',result)
    return result


class Caller(Sites, frame_closed.Fixture):
    def call(self, destination):
        name = self.ids.get(destination)
        if name == "crc":
            return super().call(destination)
        inspector = name in {"inspect_header", "inspect_header_bounded"}
        require(inspector or name in {"write_word","write_frame","write_header"}, "unmodeled frame callee")
        registers = (0,) if name == "write_word" else (0,1,4) if name == "write_frame" else (0,1)
        slots = []
        for reg in registers:
            offset = self.get(reg).offset
            require(offset % 8 == 0, "unaligned slice descriptor")
            base, count = self.descriptor(reg)
            # Prove every immutable input byte used as a source slice is defined.
            # Mutable output storage may be overwritten through its exclusive loan.
            writable = not inspector and reg == 0
            if not writable:
                self.bytes(base, count)
            slots += [dict(register=reg, displacement=-offset, length=16, alignment=8, kind="descriptor"),
                      dict(register=reg, displacement=-base, length=count, alignment=1,
                           kind="mutable data" if writable else "immutable data")]
        if inspector:
            slot = self.get(8)
            require(isinstance(slot, Stack) and slot.offset % 8 == 0, "unaligned private Header result")
            slots.append(dict(register=8, displacement=-slot.offset, length=32, alignment=8, kind="indirect return"))
        depth = -self.sp.offset
        for s in slots:
            require(s["length"] <= s["displacement"] <= depth, "private object outside caller frame")
        site = self.current_pc
        super().call(destination)  # checks writable overlap, scalar domains and public prefix constraints
        row = (depth,slots)
        require(self.observed.setdefault(site, row)==row, "inconsistent fixture ABI at repeated call")


def fixture_domains(imagefile, corefile, out, previous=None):
    im = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    out = out.resolve()
    entries = im.core_entries(core)
    by_addr = {a:f["name"]["module"]+"::"+f["name"]["name"] for i,f in enumerate(core["fns"])
               if i in entries for a,_ in [entries[i]]}
    ids = {a: name.split("::")[1] for a, name in by_addr.items() if name.startswith("frame::")}
    ids[im.address(HELPER)] = "crc"
    fixtures,code = [],bytearray()
    for fid,(start,body) in entries.items():
        fn = core["fns"][fid]
        if fn["name"]["module"] != "frame" or not fn["test"]:
            continue
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","requires","effects")),
                "closed Unit fixture required")
        name = "_mk_fn" + str(fid)
        require(im.symbol(name) == (start,body), "fixture entry changed")
        trace = Caller(im,ids)
        trace.observed = {}
        unit = trace.check(name)
        fixtures.append(dict(fid=fid, start=start, size=len(body), unit=unit,
                             observed=[[pc,*row] for pc,row in trace.observed.items()],
                             seen=sorted(i for symbol,i in trace.seen if symbol == name)))
        code.extend(body)
    data = dict(entries=sorted(by_addr.items()), fixtures=fixtures)
    templates = [HERE/"frame_paths/Loans.lean.inc", HERE/"frame_paths/Slot.lean.inc"]
    source,results = json.loads(run_checker("release/frame_paths",["domains"],[encoded(data),code],trailing=templates))
    lean(out,"ClosedFrameLoans",source)
    report=dict(image_sha256=sha(im.data),core_sha256=sha(corefile.read_bytes()),sites=results,
                assumptions=["valid private Darwin stack; incoming SP is aligned",
                             "stable process canary", "certified frame and CRC64 callees"])
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report, "fixture call-site replay mismatch")
    write_json(out/"fixture-domains.json",report)
    return report


class Fixture(Caller):
    def summarize_block(self,symbol,pc,code):
        self.visited.append(self.image.address(symbol) + 4*pc)
        return super().summarize_block(symbol,pc,code)

    def branch(self,condition):
        self.guards.append((self.visited[-1],condition))
        return super().branch(condition)

    def call(self,dest):
        name = self.ids[dest]
        depth = -self.sp.offset
        args = {}
        if name == 'crc':
            require(scalar(self.get(0)) == 0,'fixture CRC wrote output')
            args.update(data=-self.get(1).offset,count=scalar(self.get(2)))
        else:
            for reg in ((0,) if name=='write_word' else (0,1,4) if name=='write_frame' else (0,1)):
                offset,count = self.descriptor(reg)
                args[reg] = (-self.get(reg).offset,-offset,count)
            if name in ('write_frame','write_header'):
                for reg in ((2,3,5) if name=='write_frame' else (2,3,4)):
                    args[reg] = scalar(self.get(reg))
        self.callsites.append((self.visited[-1],dest,name,depth,args))
        super().call(dest)


def fixtures(image, core, out, writer, header, control, crc):
    out,writer,header,control,crc=(p.resolve() for p in (out,writer,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest=sha(image.data)
    receipt=get_report(writer,'frame-write-progress.json',digest)
    require(sha((writer/'WriteFrame.lean').read_bytes())==receipt['proof_sha256'] and
            sha((writer/'arguments/WritePaths.lean').read_bytes())==receipt['partition_sha256'],'stale frame writer proof')
    ranks=get_report(control,'bounds.json',digest)['transitive']['entry_bounds']
    entries=image.core_entries(core)
    names={base:core['fns'][i]['name']['name'] for i,(base,_) in entries.items() if core['fns'][i]['name']['module']=='frame'}
    names[image.address('_mk_crc64_xz_copy')]='crc'
    imports,_=linkage(image)
    stops=sorted(addr for addr,name in imports.items() if name in ('___stack_chk_fail','_exit'))
    paths = [out,writer,writer/'arguments',header,header/'Plain',header/'Padded',control,crc]
    templates = [HERE/'frame_paths'/(part+'.lean.inc') for part in ('Fixture','Helper','Scalar','Header','Writer')]
    rows={}
    for fid,(start,body) in entries.items():
        fn=core['fns'][fid]
        if not fn['test'] or start not in names:
            continue
        require(fn['ret']=='Unit' and not any(fn[k] for k in ('params','requires','effects')),'non-closed frame test')
        state=Fixture(image,names)
        state.observed={}
        state.visited,state.guards,state.callsites=[],[],[]
        unit=state.check('_mk_fn'+str(fid))
        t = state.terms
        data = dict(fid=fid, start=start, names=sorted(names), imports=sorted(imports), stops=stops,
                    binders=t.binders(), args=' '.join(t.vars), unit=unit, limits=ranks,
                    lines=[[v.name,typename(v.width),rhs] for v,rhs in t.lines],
                    guards=[[p,g.term.name,bool(g.sample)] for p,g in state.guards],
                    visits=len(state.visited), calls=state.callsites)
        source,row = json.loads(run_checker('release/frame_paths',['fixture'],[encoded(data),body],trailing=templates))
        require(row['module']=='FrameFixture'+str(fid), 'different frame fixture module')
        row['proof_sha256'] = compile_module(out,row['module'],source,paths)
        row['reached_transfers'] = [tuple(site) for site in row['reached_transfers']]
        rows['frame::'+names[start]] = row
    expected=7 if 'inspect_header_bounded' in names.values() else 5
    require(len(rows)==expected,'missing or unexpected frame fixture')
    result={'entries':rows,'image_sha256':digest,'domain':'closed Unit fixtures, aligned private Darwin stack, stable process guard and proved callee ABI'}
    write_json(out/'frame-fixture-progress.json',result)
    return result


def encoder_seal(image, core, out, seal, header, control, crc):
    out, seal, header, control, crc = (p.resolve() for p in (out,seal,header,control,crc))
    out.mkdir(parents=True, exist_ok=True)
    field_marks.bind(core)
    entries = {'::'.join(core['fns'][i]['name'][key] for key in ('module','name')): Routine(*row)
               for i,row in image.core_entries(core).items()}
    encoder, child = entries['encoder::seal'], entries['frame::seal_frame']
    digest = sha(image.data)
    proof = get_report(seal,'frame-seal-progress.json',digest)
    require(proof['pc'] == child.base and proof['proof_sha256'] == sha((seal/'SealFrame.lean').read_bytes())
            and proof['partition_sha256'] == sha((seal/'arguments/SealPaths.lean').read_bytes()),
            'seal wrapper callee proof changed')
    for inputs in product(range(3),range(2),range(2),range(2),range(2)):
        path = field_marks.Marker('seal',*inputs)
        path.exec(encoder,child.base)
        path.verify()
    templates = [HERE/'frame_paths/Encoder.lean.inc', HERE/'encoder_seal_machine.lean.inc',
                 HERE/'encoder_seal_progress.lean.inc']
    data = dict(start=encoder.base, target=child.base, seen=sorted(encoder.seen))
    code = b''.join(w.to_bytes(4,'little') for w in encoder.words)
    source,row = json.loads(run_checker('release/frame_paths',['encoder'],[encoded(data),code],trailing=templates))
    proof_hash = compile_module(out,'EncoderSeal',source,
                                [out,seal,seal/'arguments',header,header/'Plain',header/'Padded',control,crc])
    result = {'image_sha256':digest, 'entry':'encoder::seal', **row, 'proof_sha256':proof_hash,
              'domain':proof['domain'], 'theorem':'EncoderSeal.nativeReturns'}
    write_json(out/'encoder-seal-progress.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'):
        cli.add_argument(k,type=Path)
    cli.add_argument('archives',nargs='*',type=Path,help='[HEADER] CONTROL CRC except for domains')
    cli.add_argument('--entry',choices=('seal_frame','write_frame','open_frame','fixtures','encoder','domains'),
                     default='seal_frame')
    cli.add_argument('--frame-proof',type=Path,help='write_frame archive for fixtures or seal_frame archive for encoder')
    cli.add_argument('--replay-arguments',type=Path)
    cli.add_argument('--replay',type=Path,help='previous fixture-domains.json for domains')
    a = cli.parse_args()
    if a.entry != 'domains' and a.replay:
        cli.error('--replay applies to domains')
    if a.entry == 'domains':
        if a.archives or a.frame_proof or a.replay_arguments:
            cli.error('domains expects IMAGE CORE OUT and optionally --replay REPORT')
        report = fixture_domains(a.image,a.core,a.out,a.replay)
        print('Verified private frame call domains:',len(report['sites']))
    elif a.entry in ('fixtures','encoder'):
        if len(a.archives) != 3 or a.frame_proof is None or a.replay_arguments:
            cli.error('fixtures and encoder expect --frame-proof DIR IMAGE CORE OUT HEADER CONTROL CRC')
        check = fixtures if a.entry == 'fixtures' else encoder_seal
        result = check(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.frame_proof,*a.archives)
        print(list(result['entries']) if a.entry == 'fixtures' else result['entry'])
    elif a.frame_proof is not None:
        cli.error('--frame-proof applies to fixtures and encoder')
    elif a.entry == 'open_frame':
        if len(a.archives) != 2:
            cli.error('open_frame expects IMAGE CORE OUT CONTROL CRC')
        result = open_frame(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,replay=a.replay_arguments)
        print(result['entry'])
    else:
        if len(a.archives) != 3:
            cli.error('frame writers expect IMAGE CORE OUT HEADER CONTROL CRC')
        result = run(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,name=a.entry,replay=a.replay_arguments)
        print(result['entry'])
