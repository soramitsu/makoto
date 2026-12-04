"""Compose the eight inline SHA stream loops and all calls in four linked closed fixtures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.compose_sha import compressors, prove_caller
from release.compose_sha_final_domains import rows, lean_goal
from release.control_bounds import successors
from release.sha_entry_progress import array
from sha_test_entries import Test

OWNERS = {'sha2::known_answers_and_padding', 'sha2::incremental_across_blocks',
          'sha512::widths_and_padding', 'sha512::split_message_and_bad_width'}


def run(image, core, out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir, small_dir=None):
    out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir = [Path(p).resolve() for p in
        (out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir)]
    out.mkdir(exist_ok=True, parents=True)
    fingerprint = sha(image.data)
    streams = get_report(stream_dir, 'stream-bounds.json', fingerprint)
    small = get_report(Path(small_dir or entries_dir), 'finalize-progress.json', fingerprint)
    big = get_report(final_dir, 'sha512-final-progress.json', fingerprint)
    digest = get_report(digest_dir, 'sha512-digest-progress.json', fingerprint)
    domains = get_report(domain_dir, 'domains.json', fingerprint)
    expected = [(stream_dir/'ShaStreamCost.lean', streams['proof_sha256']),
                (entries_dir/'FinalizeProgress.lean', small['proof_sha256']),
                (final_dir/'Sha512FinalProgress.lean', big['proof_sha256']),
                (digest_dir/'Sha512DigestProgress.lean', digest['proof_sha256']),
                *((domain_dir/name, checksum) for name,checksum in domains['verification_sources'].items())]
    require(all(sha(path.read_bytes()) == h for path,h in expected),'stale imported SHA source')
    records, _, names = rows(image, core)
    functions = {name:base for base,name in names.items()}
    ids = {pc:fid for fid,(pc,_) in image.core_entries(core).items()}
    targets = compressors(image, core)
    imports, probes = linkage(image)
    stops = sorted(p for p,n in imports.items() if n in ('_exit','___stack_chk_fail'))
    paths = [out, digest_dir, final_dir, entries_dir, stream_dir, domain_dir, fixtures_dir, final_dir/'control']
    defs = 'def env : Env := ⟨' + ','.join(map(literal,(image.starts,sorted(imports),stops,sorted(probes)))) + '⟩'
    shared = ('import Sha512DigestProgress\nimport ShaLoans\nimport FinalizerDomains\nimport ShaTests\nimport Lean\n'+
              (HERE/'sha_closed_progress.lean.inc').read_text())
    compile_module(out,'ShaClosedModel',shared,paths)

    def fixture(name):
        base = functions[name]
        code = words(image._function_bytes(base))
        end = base+4*len(code)
        fid = ids[base]
        edges = {}
        calls = {}
        for i,w in enumerate(code):
            pc = base+4*i
            kind, dst = successors(pc,w,imports,probes,image.starts,None)
            if kind == 'call':
                calls[pc] = dst[0]
                dst = dst[1:]
            edges[pc] = kind,dst
        comp = [(int((p-base)//4),d) for p,d in calls.items() if d in targets]
        ds,_ = annotate(base,code,set(image.starts),imports,probes)
        require(all(v is not None for v in ds),'unclassified private frame')
        depth = max(ds)
        test = Test(image,imports,names)
        f = core['fns'][fid]
        require(f['test'] and f['params']==[] and f['ret']=='Unit' and not f['effects'] and not f['requires'],
                'not a closed Unit fixture')
        test.run(base, image._function_bytes(base))
        require(test.reg[0] == 0 and min(w[0] for w in test.writes) == -depth, 'invalid fixture stack/return')
        imported = set((fixtures_dir/'ShaTests.lean').read_text().splitlines())
        chunks = []
        for offset in range(0,len(test.writes),20):
            label = f'writes{fid}_{offset}'
            require(f'def {label} : List Store := '+str(test.writes[offset:offset+20]) in imported,
                    'fixture store trace differs from its private memory proof')
            chunks.append(label)
        require(f'def writes{fid} : List Store := '+ ' ++ '.join(chunks) in imported,'incomplete fixture writes')
        src = ['import ShaClosedModel','open Norito.Native.Flow Norito.Release.ShaEntry Norito.Release.ClosedSHA',
               'open Norito.Native.ShaStream Norito.Native.StreamBounds','set_option maxRecDepth 65536',
               'set_option maxHeartbeats 0','set_option linter.unusedVariables false',f'namespace ClosedFixture{base}']
        if comp:
            with tempfile.TemporaryDirectory() as temporary:
                tmp = Path(temporary)
                owned,_ = prove_caller(base,code,ds,comp,names,defs,targets,tmp,lambda *_: None)
                text = (tmp/f'ShaLoansAt{base}.lean').read_text()
            src.extend(['namespace Frame',text.removeprefix('import ShaLoans\n'),'end Frame'])
        else:
            owned=[]
        src.extend([defs, f'def raw : Array Nat := {array(code)}'])
        subsites = {}
        for site, dst in calls.items():
            callee = names[dst]
            child = f'C{site}'
            if dst in targets:
                bits = targets[dst][1]
                mod = 'Compressor'+callee.split('::')[0].capitalize()
                cost = 2945 if bits==32 else 4801
                prop = (f'Frame.code = raw ∧ {mod}.machineWords = {words(image._function_bytes(dst))} ∧ '
                        f'(∀ input oracle, Norito.Native.FixedRounds.returns {mod}.machine oracle {cost} 0 input = true) ∧ '
                        f'CompressorLoan Frame.env Frame.f Frame.atPC {site} {dst} {bits}')
                proof = f'⟨rfl,by decide +kernel,{mod}.allInputs,Frame.composed{site}⟩'
            else:
                ls = [(r,j) for j,r in enumerate(records) if r[0]==site]
                require(len(ls)==1, 'ambiguous closed fixture call loan')
                row,j = ls[0]; loan = lean_goal(row,j,proposition_only=True); loan_pf = f'domains{site}_{j}'
                if callee == 'sha2::finalize':
                    cost=small['complete_instruction_bound']; ns='FinalizeProgress'
                    prop=f'{ns}.raw = {array(words(image._function_bytes(dst)))} ∧ {ns}.Done {dst} {cost}'
                    proof=f'⟨by decide +kernel,{ns}.finalizeFinishes⟩'
                elif callee == 'sha512::finalize':
                    cost=big['complete_instruction_bound']; tag,cap=row[3],row[4]
                    require(tag in range(4) and isinstance(cap,int),'invalid concrete SHA finalizer tag/capacity')
                    prop=f'Sha512FinalProgress.raw = {array(words(image._function_bytes(dst)))} ∧ ∀ (used : BitVec 64) (stable : Bool), ∃ r, Sha512FinalProgress.Runs Sha512FinalProgress.machine (Sha512FinalProgress.classify {tag} {cap} used stable) Sha512FinalProgress.initial r ∧ r.cost ≤ {cost}'
                    proof=f'by refine ⟨by decide +kernel,?_⟩; intro used stable; obtain ⟨r,path,t,_,_⟩ := Sha512FinalProgress.nativeFinishes {tag} {cap} used stable; exact ⟨r,path,t⟩'
                else:
                    require(callee=='sha512::digest','unknown fixture call')
                    cost=digest['entries'][callee]['inclusive_u64_instruction_bound'];ns=f'CompleteSha512Digest.E{dst}'
                    prop=f'{ns}.raw = {array(words(image._function_bytes(dst)))} ∧ {ns}.Done {dst} {cost}'
                    proof=f'⟨by decide +kernel,{ns}.entryFinishes⟩'
                prop,proof=f'({prop}) ∧ ({loan})',f'⟨{proof},{loan_pf}⟩'
            src.extend([f'def {child} : Prop := {prop}', f'theorem ok{site} : {child} := {proof}'])
            subsites[site]=(dst,cost)
        phases={}
        for row in (r for r in streams['sites'] if r['caller']==name):
            first,limit,call,body,leave=(row[k] for k in ('byte_phase_entry_pc','exclusive_limit','compressor_pc','compressor','exit_pc'))
            start=first-12; i=(start-base)//4
            seed=next(j for j in range(i-1,-1,-1) if code[j]==0xd2800014)
            begin=base+4*seed; head=i-seed; length=(leave-start)//4; idx=(call-start)//4
            require(row['mode']=='countup' and row['counter_register']==20 and code[i-1]==0x14000004
                    and idx==11 and calls[call]==body and length==14,'changed linked count-up loop')
            mod='Compressor'+names[body].split('::')[0].capitalize(); cost=row['callee_instructions']; charge=(14*limit+11)*(cost+1)
            src.extend([f'def Phase{begin} : Prop := Norito.Release.ClosedSHA.setup ((raw.extract {seed} {i}).toList) = true ∧',
                        f'  (raw.extract {i} {i+length}).toList = raw{start} ∧ decoded{start} = some (up {limit}) ∧',
                        f'  C{call} ∧ ∀ z, Norito.Native.StreamBounds.Finishes (up {limit}) {idx} {mod}.machine {charge} ⟨3,0,z⟩',
                        f'theorem phase{begin} : Phase{begin} := ⟨by decide +kernel, by decide +kernel,lifted{start},ok{call},',
                        f'  fun z => complete{start} 0 z (by decide) (up {limit}) lifted{start}⟩'])
            src.append(f'theorem rejectsSeed{begin} : Norito.Release.ClosedSHA.setup (((raw.set! {seed} {0xd2800014+(limit<<5)}).extract {seed} {i}).toList) = false := by decide +kernel')
            phases[begin]=(leave,head+charge,call,limit)
            for p in range(begin,leave,4):
                edges.pop(p)
            edges[begin]='bytes',(leave,)
        middle=set(p for a,(z,_,_,_) in phases.items() for p in range(a+4,z,4))
        require(all(p in edges for _,ds_ in edges.values() for p in ds_),'entry into interior of fixture phase')
        src+=['def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do',f'  guard ({base} ≤ p && p < {end} && (p-{base})%4 == 0)']
        for a,(leave,*_) in phases.items():
            src.extend([f'  if p = {a} then return .bytes {leave}',f'  guard (!(p > {a} && p < {leave}))'])
        src.append(f'  return .op (← Norito.Release.Bounds.decode env false {base} {end} p (← raw[(p-{base})/4]?))')
        src+=['def Child (p d k : Nat) : Prop := match p with']
        for site,(dst,cost) in subsites.items():
            if site not in middle: src.append(f'  | {site} => d = {dst} ∧ k = {cost} ∧ C{site}')
        src.extend(['  | _ => False','def Phase (p k : Nat) : Prop := match p with'])
        for p,(_,cost,_,_) in phases.items():src.append(f'  | {p} => k = {cost} ∧ Phase{p}')
        src.extend(['  | _ => False','abbrev Done := Completes atPC Child Phase'])
        costs={}
        for pc in TopologicalSorter({p:ds_ for p,(_,ds_) in edges.items()}).static_order():
            kind,dests=edges[pc];extra=1; proof=['(by decide +kernel)']
            if kind=='bytes':extra=phases[pc][1];proof.append(f'(k := {extra}) ⟨rfl,phase{pc}⟩')
            if kind=='call':extra+=subsites[pc][1];proof.append(f'(k := {extra-1}) ⟨rfl,rfl,ok{pc}⟩')
            costs[pc]=extra+max((costs[t] for t in dests),default=0)
            proof.extend(f'p{t}' for t in dests)
            kind={'return':'ret','next':'go'}.get(kind,kind)
            src.append(f'theorem p{pc} : Done {pc} {costs[pc]} := .{kind} '+ ' '.join(proof))
        src.extend([f'theorem entryReturns : Done {base} {costs[base]} ∧ writes{fid}.all (Norito.Native.PrivateWrites.valid (-{depth})) = true := ⟨p{base}, valid{fid}⟩',
                    'open Lean in','run_cmd do','  for a in ← collectAxioms ``entryReturns do',
                    '    unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"',
                    '#print axioms entryReturns', f'end ClosedFixture{base}'])
        source='\n'.join(src)+'\n'; module=f'ClosedFixture{base}'
        digest_=compile_module(out,module,source,paths)
        return name,dict(pc=base,words=len(code),calls={p:names[d] for p,d in calls.items()},
                         phases={p:dict(exit=z,inclusive_cost=k,compressor_call=c,count=n) for p,(z,k,c,n) in phases.items()},
                         instruction_bound_including_ret=costs[base],stack_bytes=depth,compressor_loans=owned,
                         proof_sha256=digest_,module=module)

    with ThreadPoolExecutor(max_workers=4) as pool:
        result=dict(pool.map(fixture,sorted(OWNERS)))
    require(sum(len(r['phases']) for r in result.values())==8, 'missing SHA fixture loops')
    report=dict(image_sha256=fingerprint,entries=result,domain='closed Unit fixtures, normal typed ABI and private valid stack; includes terminal guard failure')
    write_json(out/'sha-closed-progress.json',report);return report

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('image','core','out','streams','entries','final','digest','domains','fixtures'):
        cli.add_argument('--'+name,required=True,type=Path)
    cli.add_argument('--small',type=Path)
    a=cli.parse_args();print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.streams,a.entries,a.final,a.digest,a.domains,a.fixtures,a.small)['entries'].keys())
