"""Follow each closed frame fixture to Unit, including its actual callee arguments and complete call chains."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import linkage, words
from frame_closed import scalar
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.checksum_domains_fixtures import Caller
from release.frame_seal_progress import bindings, sequence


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


def callee(site, ranks):
    pc,dest,name,depth,args = site
    def ptr(displacement):
        return f'(sp-{displacement})'
    def word(value):
        return f'({value} : BitVec 64)'
    if name=='crc':
        d,n = args['data'],args['count']
        require(0 <= n <= d <= depth,'invalid fixture CRC window')
        return (f'({ptr(d)} ≠ 0 ∧ {ptr(d)} ≤ 0xffffffffffffffff-{n} ∧ '
                f'(sp-{depth}) ≤ {ptr(d)} ∧ {ptr(d)}+{n} ≤ sp) ∧ '
                'WriteFrame.propositionOf Norito.Release.Crc64Progress.helperReturns',
                ['  constructor','  · bv_omega','  · exact Norito.Release.Crc64Progress.helperReturns'])
    if name in ('inspect_header','inspect_header_bounded','write_word'):
        bound = ranks['frame::'+name]
        return (f'∀ picks, Norito.Release.Bounds.runs (Norito.Release.Bounds.program env false imageTable) picks {bound} [{dest}] = true',
                [f'  exact entryFinishes {dest} {bound} (by decide +kernel)'])
    if name=='write_header':
        (od,out,cap),(sd,schema,slen) = args[0],args[1]
        layout,start,n = args[2],args[3],args[4]
        require(slen==16,'untyped header schema')
        a = f'{ptr(od)} {ptr(sd)} {ptr(out)} {ptr(schema)} bytes {word(cap)} {word(layout)} {word(start)} {word(n)}'
        group,side = ('Plain','inl') if start==40 else ('Padded','inr')
        return ('∀ bytes : BitVec 128, WriteFrame.HeaderDone '+a,
                ['  intro bytes',f'  have h : HeaderGuards{group}.valid {a} = true := by',
                 f'    unfold HeaderGuards{group}.valid','    simp <;> bv_omega',
                 f'  obtain ⟨run,ret⟩ := HeaderProgress.{group}.entryReturns {a} h',
                 f'  exact ⟨_,_,_,Or.{side} run,ret⟩'])
    require(name=='write_frame','unexpected closed frame call')
    (od,out,cap),(sd,schema,slen),(pd,src,plen) = args[0],args[1],args[4]
    a = ' '.join([ptr(out),ptr(schema),ptr(src),ptr(od),ptr(sd),ptr(pd),
                  *map(word,(cap,slen,plen,args[5],args[3],args[2])),'crc'])
    return (f'∀ crc hOut hSchema : BitVec 64, ∀ bytes : BitVec 128, WriteFrame.Done {a} hOut hSchema bytes',
            ['  intro crc hOut hSchema bytes',f'  apply WriteFrame.nativeReturns',
             '  unfold WritePaths.valid','  simp <;> bv_omega'])


def run(image, core, out, writer, header, control, crc):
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
        bind=state.terms.binders()
        args=' '.join(state.terms.vars)
        depth=max((site[3] for site in state.callsites),default=0)
        pcs=[(p,d) for p,d,*_ in state.callsites]
        require(len(set(pcs))==len(pcs),'repeated call with different fixture operands')
        encoded=sequence(f'({p},{d})' for p,d in pcs)
        paths=[out,writer,writer/'arguments',header,header/'Plain',header/'Padded',control,crc]
        module='FrameFixture'+str(fid)
        ns='ClosedFrame'+str(fid)
        lines=['import WriteFrame','import Lean',f'namespace {ns}','set_option maxRecDepth 65536',
               'set_option maxHeartbeats 0','set_option linter.unusedVariables false',unit,
               f'def raw : Array Nat := #{words(body)}',f'def entry := {start}',
               f'def domains : Norito.Native.Flow.Env := ⟨#{sorted(names)},#{sorted(imports)},#{stops},#[]⟩',
               f'def actual {bind} : List (Nat × Bool) :=\n'+bindings(state.terms,sequence(f'({p},{g.term.name})' for p,g in state.guards)),
               'def fixed : List (Nat × Bool) := '+sequence(f'({p},{str(bool(g.sample)).lower()})' for p,g in state.guards),
               f'def calls : List (Nat × Nat) := {encoded}',f'theorem guarded {bind} : actual {args} = fixed := by',
               '  unfold actual fixed; simp +zetaDelta',
               f'theorem fixedRun : WriteFrame.trace domains entry raw {len(state.visited)} entry fixed = some calls := by decide +kernel']
        for site in state.callsites:
            pc,_,_,_,_ = site
            contract,proof=callee(site,ranks)
            lines += [f'def At{pc} (sp : BitVec 64) : Prop := {contract}',
                      f'theorem finishes{pc} (sp : BitVec 64) (room : {depth} < sp) : At{pc} sp := by',
                      f'  unfold At{pc}',*proof]
        lines += ['def child (sp : BitVec 64) : Nat × Nat → Prop']
        for pc,dest,*_ in state.callsites:
            lines += [f'  | ({pc},{dest}) => At{pc} sp']
        lines += ['  | _ => False','def children (sp : BitVec 64) : List (Nat × Nat) → Prop',
                  '  | [] => True','  | site::rest => child sp site ∧ children sp rest',
                  f'theorem nativeReturns {bind} (sp : BitVec 64) (room : {depth} < sp) :',
                  f'    WriteFrame.trace domains entry raw {len(state.visited)} entry (actual {args}) = some calls ∧',
                  f'    children sp calls ∧ WriteFrame.propositionOf (closed{fid} {args}) := by',
                  f'  rw [guarded]','  refine ⟨fixedRun, ?_, closed'+str(fid)+' '+args+'⟩']
        term='True.intro'
        for pc,*_ in reversed(state.callsites):
            term=f'⟨finishes{pc} sp room,{term}⟩'
        lines += ['  exact '+term, f'end {ns}','open Lean in','run_cmd do',
                  '  let allowed := (← collectAxioms ``WriteFrame.nativeReturns) ++ #[`propext,`Quot.sound,`Classical.choice]',
                  f'  for ax in ← collectAxioms ``{ns}.nativeReturns do',
                  '    unless allowed.contains ax do throwError "unexpected axiom {ax}"',f'#print axioms {ns}.nativeReturns']
        proof=compile_module(out,module,'\n'.join(lines)+'\n',paths)
        rows['frame::'+names[start]]={'pc':start,'caller_instructions':len(state.visited),'reached_transfers':pcs,
                                      'stack_at_calls':depth,'proof_sha256':proof,'module':module}
    expected=7 if 'inspect_header_bounded' in names.values() else 5
    require(len(rows)==expected,'missing or unexpected frame fixture')
    result={'entries':rows,'image_sha256':digest,'domain':'closed Unit fixtures, aligned private Darwin stack, stable process guard and proved callee ABI'}
    write_json(out/'frame-fixture-progress.json',result)
    return result


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','out','writer','header','control','crc'):
        cli.add_argument(arg,type=Path)
    a=cli.parse_args()
    print(list(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.writer,a.header,a.control,a.crc)['entries']))
