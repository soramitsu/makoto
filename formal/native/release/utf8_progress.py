"""Certify bounded progress of the linked public SIMD UTF-8 validator, including its actual short scalar entry."""
import argparse
from collections import deque
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN,linkage,signed,words
from macho import Image,require
from norito import sha,write_json
import utf8

W=2**64


def op_at(code,base,pc,memcpy,scalar):
    i=(pc-base)//4; w=code[i]
    def target(w,n):return pc+4*signed((w>>5)%2**n,n)
    if pc==scalar:return ('scalar',)
    if w==0xd65f03c0:return ('ret',)
    if w&0xffc003ff==0xf100005f:
        k=w>>10&4095;b=code[i+1]
        require(b&0xff000010==0x54000000,'nonconditional X2 comparison')
        t=target(b,19)+4
        if b%16==2:return ('atLeast',k,t,pc+8)
        if b%16==3:return ('atLeast',k,pc+8,t)
        if b%16==8:return ('atLeast',k+1,t,pc+8)
        raise ValueError('unknown UTF count branch')
    if w&0xffc003ff==0xd1000042:return ('subtract',w>>10&4095,pc+4)
    if w&0xfff8001f==0x37380008:return ('choose',target(w,14),pc+4)
    if w&0xff00001f==0xb4000002:return ('atLeast',1,pc+4,target(w,19))
    if w>>26==5:return ('next',pc+4*signed(w%2**26,26))
    if w>>26==37:
        require(pc+4*signed(w%2**26,26)==memcpy,'unknown returning callee')
        return ('libc',pc+4)
    return ('next',pc+4)  # Every such proposal must pass Lean's independent quiet decoder.


def next_bounds(op,lo,hi):
    kind,*a=op
    if kind in ('scalar','ret'): return []
    if kind=='libc':return [(a[0],0,W-1)]
    if kind=='next':return [(a[0],lo,hi)]
    if kind=='choose':return [(t,lo,hi) for t in a]
    if kind=='subtract':
        k,t=a;require(k>0 and k<=lo,'X2 subtraction can wrap or stall')
        return [(t,lo-k,hi-k)]
    k,yes,no=a
    return [(t,l,h) for t,l,h in ((yes,max(lo,k),hi),(no,lo,min(hi,k-1))) if l<=h]


def certificate(base,code,memcpy,*,entries=(0x1d8,0x414,0x370)):
    fast,early,scalar=(base+offset for offset in entries)
    intervals={};ops={}
    work=deque([(fast,1,W-1),(early,0,W-1)])
    while work:
        pc,lo,hi=work.popleft()
        require(base<=pc<base+4*len(code) and (pc-base)%4==0,'unbounded control transfer')
        old=intervals.get(pc)
        if old and old[0]<=lo and hi<=old[1]:continue
        if old:lo,hi=min(lo,old[0]),max(hi,old[1])
        intervals[pc]=lo,hi; op=op_at(code,base,pc,memcpy,scalar);ops[pc]=op
        work.extend(next_bounds(op,lo,hi))
    require(set(ops.values())>={('scalar',),('ret',)} and len([1 for op in ops.values() if op[0]=='libc'])==1,
            'missing reachable UTF terminal or tail copy')
    graph={p:tuple(t for t,_,_ in next_bounds(op,*intervals[p])) if op[0]!='subtract' else () for p,op in ops.items()}
    credits={}
    for p in TopologicalSorter(graph).static_order():
        credits[p]=1+max((credits[q] for q in graph[p]),default=0)
    # After the tail import the count is caller-scratch. Erasing it from this
    # suffix's ranking proof permits every possible returning libc register value.
    lib,=[p for p,op in ops.items() if op[0]=='libc']; pending=[lib+4,early];dead=set()
    while pending:
        p=pending.pop()
        if p not in dead:
            dead.add(p);require(ops[p][0] in ('next','ret'),'tail reads caller-clobbered X2')
            pending.extend(graph[p])
    return ops,intervals,credits,dead


def rank_theorems(base,memcpy,scalar,ops,iv,credit,dead,decode="decode"):
    """Prove each proposed control rank and bind every row to the target instruction decoder."""
    lines=[]
    pts=sorted(ops)
    for p in pts:
        op,*fields=ops[p];a=' '.join(map(str,fields))
        l,h=iv[p];live=str(p not in dead).lower()
        lines.append(f'def r{p} : Row := ⟨.{op} {a},{l},{h},{credit[p]},{live}⟩')
    lines+=['def table : Nat → Option Row',*[f'  | {p} => some r{p}' for p in pts],'  | _ => none']
    for p in pts:
        op,*a=ops[p]
        lines += [f'theorem local{p} : Safe table scale r{p} := by','  intro n b clobber lo hi',
                  f'  change {iv[p][0]} ≤ n at lo',f'  change n ≤ {iv[p][1]} at hi']
        if op=='subtract':
            k=a[0]
            lines += [f'  have subtract : (n+2^64-{k})%2^64 = n-{k} := by omega']
        if op=='libc':lines.append('  have bound := clobber.isLt')
        # Keep the lookup opaque outside of the closed concrete `rfl`. Expanding
        # a hundred-way instruction table at every arithmetic proof is costly.
        def premise(q,indent,branch=None):
            dst=f'r{q}'
            if branch:
                lines.append(indent+f'simp only [r{p},eval,{branch}]')
            lines.append(indent+f'refine ⟨{dst},rfl,?_,?_,?_⟩')
            simp=f'r{p},{dst},rank,scale'
            if op=='subtract': simp+=',subtract'
            lines.append(indent+f'all_goals simp [{simp}] <;> omega')
        if op=='choose':
            lines.append('  cases b')
            lines.append('  case false =>')
            premise(a[1],'    ')
            lines.append('  case true =>')
            premise(a[0],'    ')
        elif op=='atLeast':
            lines.append(f'  by_cases bound : {a[0]} ≤ n')
            lines.append('  case pos =>')
            if iv[p][1]<a[0]:lines.append('    omega')
            else:premise(a[1],'    ','if_pos bound')
            lines.append('  case neg =>')
            if a[0]<=iv[p][0]:lines.append('    omega')
            else:premise(a[2],'    ','if_neg bound')
        elif op in ('subtract','next','libc'):
            premise(a[-1],'  ')
        elif op=='scalar':lines.append('  exact ⟨by omega,by omega⟩')
        else:lines.append('  trivial')
    lines+=['theorem safe : ∀ p r, table p = some r → Safe table scale r := by',
            '  intro p r found','  unfold table at found','  split at found']
    lines.extend(f'  · cases found; exact local{p}' for p in pts)
    lines+=['  · contradiction',
            f'def decodedTable (pc : Nat) : Option Row := do',
            '  let r ← table pc',
            f'  let op ← {decode} raw {base} {memcpy} {scalar} pc',
            '  guard (op == r.op)','  return r',
            'theorem authenticated : decodedTable = table := by','  funext pc','  unfold decodedTable table','  split']
    lines.extend('  · decide +kernel' for _ in pts)
    return [*lines, '  · rfl']


def module_source(base,code,memcpy,ops,iv,credit,dead):
    scale=max(credit.values())+1
    lines=['import Flow','import Std.Tactic','set_option linter.unusedVariables false','set_option linter.unusedSimpArgs false','set_option maxRecDepth 32768',
           'set_option maxHeartbeats 6000000',(HERE/'text_imports.lean.inc').read_text(),
           (HERE/'utf8_progress.lean.inc').read_text(),'namespace Norito.Release.Utf8Progress',
           f'def raw : Array Nat := #{code}',f'def scale : Nat := {scale}']
    lines.extend(rank_theorems(base,memcpy,base+0x370,ops,iv,credit,dead))
    lines+=[f'def prefixWords : List Nat := {code[:19]}',
            f'def entry (first last size : Nat) := Norito.Release.TextImports.validPrelude {base} prefixWords first last size',
            f'theorem enters (first last size : Nat) : entry first last size = some (if first ≤ last ∧ last ≤ size ∧ first < last then {base+0x1d8} else {base+0x414}) := by',
            '  by_cases under : last < first <;> by_cases over : size < last <;> by_cases empty : last-first = 0',
            '  all_goals first | omega | simp [entry,prefixWords,Norito.Release.TextImports.validPrelude,',
            '    Norito.Release.TextImports.condTarget,Norito.Native.Flow.bits,Norito.Native.Flow.target,',
            '    Norito.Native.Flow.signed,guard,under,over,empty] <;> omega',
            'def entryCount (first last size : Nat) := if last < first ∨ size < last then last else last-first',
            f'theorem vectorOrScalarExit (first last size : Nat) (domain : first < 2^64 ∧ last < 2^64 ∧ size < 2^64) :',
            f'    ∃ pc, entry first last size = some pc ∧ Reaches decodedTable ({scale}*(last-first)+{scale}) pc (entryCount first last size) := by',
            '  rw [enters,authenticated]','  split <;> rename_i h',
            f'  · refine ⟨_,rfl,exits table scale safe _ _ _ r{base+0x1d8} rfl ?_ ?_ ?_⟩',
            f'    all_goals simp [r{base+0x1d8},rank,scale,entryCount] <;> first | omega | split <;> omega',
            f'  · refine ⟨_,rfl,exits table scale safe _ _ _ r{base+0x414} rfl ?_ ?_ ?_⟩',
            f'    all_goals simp [r{base+0x414},rank,scale,entryCount] <;> first | omega | split <;> omega']
    copy,=[p for p,o in ops.items() if o[0]=='libc']
    setup=[base+0x224,base+0x228,base+0x22c]
    lines.extend([
        f'theorem tailCount (n : Nat) (lo : r{copy}.low ≤ n) (hi : n ≤ r{copy}.high) : 1 ≤ n ∧ n ≤ 15 := ⟨lo,hi⟩',
        f'theorem tailABI (sp src len pos n : Nat) (frame : 128 ≤ sp ∧ sp < 2^64)',
        '    (address : src+len < 2^64) (inside : pos+n ≤ len) (tail : n ≤ 15)',
        '    (separate : src+len ≤ sp-128 ∨ sp ≤ src) :',
        '    src+pos+n < 2^64 ∧ sp-32+n ≤ sp ∧ (src+pos+n ≤ sp-32 ∨ sp-32+n ≤ src+pos) := by omega',
        f'theorem scalarSetup : raw[{(setup[0]-base)//4}]! = 0x52800028 ∧ raw[{(setup[1]-base)//4}]! = 0x52800020 ∧',
        f'    decode raw {base} {memcpy} {base+0x370} {setup[2]} = some (.next {base+0x370}) := by decide +kernel',
    ])
    # Actual TBNZ tests W8 bit 7. Redirect its taken edge back to itself
    # without touching a register, the pointer or memory. 64 input bytes of
    # FF make the previously verified UMAXV/OR classifier take that edge.
    pc,=[p for p,o in ops.items() if o[0]=='choose'];i=(pc-base)//4;bad=code[i]&~(0x3fff<<5)
    lines += [f'theorem mutationDecoded : decode (raw.set! {i} {bad}) {base} {memcpy} {base+0x370} {pc} = some (.choose {pc} {pc+4}) := by decide +kernel',
              f'theorem mutationSelf (n : Nat) (clobber : BitVec 64) : eval (.choose {pc} {pc+4}) n true clobber = .next {pc} n := rfl',
              f'def mutatedTable (p : Nat) := if p={pc} then some {{r{pc} with op := .choose {pc} {pc+4}}} else table p',
              f'theorem mutatedDoesNotReturn (n fuel : Nat) : ¬ Reaches mutatedTable fuel {pc} n := by',
              '  induction fuel with','  | zero => simp [Reaches]','  | succ k ih =>',
              '    rintro ⟨r,h,step⟩','    simp [mutatedTable] at h; subst r',
              '    exact ih (step true 0)',
              'end Norito.Release.Utf8Progress']
    return '\n'.join(lines)+'\n',dict(pc=pc,original=code[i],mutant=bad)


def run(image,core,out):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    native=utf8.run(image,core,release=True)
    entries=image.core_entries(core)
    fid,=[i for i,f in enumerate(core['fns']) if f['name']=={'module':'simdutf8','name':'valid_utf8'}]
    base,raw=entries[fid];code=words(raw);imports,_=linkage(image)
    memcpy,=[p for p,s in imports.items() if s=='_memcpy']
    ops,iv,credit,dead=certificate(base,code,memcpy)
    source,mutation=module_source(base,code,memcpy,ops,iv,credit,dead)
    env=dict(os.environ,LEAN_PATH=str(out))
    for name,txt in [('Flow',(HERE.parent/'Flow.lean').read_text()),('Utf8Progress',source)]:
        f=out/(name+'.lean');f.write_text(txt)
        subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',f.with_suffix('.olean'),f],cwd=PIN,env=env,check=True)
        subprocess.run(['leanchecker',name],cwd=PIN,env=env,check=True)
    bound=max(credit.values())+1
    rpt=dict(name='simdutf8::valid_utf8',start=base,image_sha256=sha(image.data),source_sha256=sha(source.encode()),
             checked_control_points=len(ops),scale=bound,scalar_entry=base+0x370,tail_copy=next(p for p,q in ops.items() if q[0]=='libc'),
             vector_or_scalar_step_bound=f'{2*bound}*(last-first)+{2*bound+19}',
             body_semantics=native,mutation=mutation,
             premise='valid readable slice and 128-byte private stack; bounded Darwin tail memcpy returns')
    write_json(out/'utf8-progress.json',rpt);return rpt


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'):p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args(); print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['checked_control_points'],'UTF control points')
