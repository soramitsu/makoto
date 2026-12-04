"""Prove the Darwin memory-call domains and dead fallback calls in the linked Text closure."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, literal, signed, words
from macho import Image, require
from norito import write_json
from text_copy import run as copy_proofs
from text_object import run as object_proofs
from utf8 import run as utf8_proofs

ROOTS = ('text::empty','text::assign','text::copy')
VALID = 'simdutf8::valid_utf8'
WORDS = 'simdutf8::utf8_words'
BLOCK = 'simdutf8::utf8_block'


def transfer(pc, w):
    return pc+4*signed(w%2**26,26)


def inventory(image,core):
    entries = image.core_entries(core)
    routines = {f'{core["fns"][i]["name"]["module"]}::{core["fns"][i]["name"]["name"]}':(a,words(b))
                for i,(a,b) in entries.items()}
    imports,probes = linkage(image)
    names = {a:n for n,(a,_) in routines.items()}
    pending = [*ROOTS,'payload::valid_utf8']
    seen = set()
    memory, internal = [],[]
    while pending:
        caller = pending.pop()
        if caller in seen:
            continue
        seen.add(caller)
        base, code = routines[caller]
        for j, w in enumerate(code):
            pc = base+4*j
            if w == 0xd63f0200:
                require(pc in probes, 'unexpected indirect call')
            if w>>26 not in (5,37):
                continue
            dest = transfer(pc,w)
            if w>>26 == 5 and base <= dest < base+4*len(code):
                continue
            site = dict(caller=caller,pc=pc,index=j,target=dest,transfer="tail" if w>>26==5 else "call")
            if dest in names:
                name = names[dest]
                pending.append(name)
                internal.append({**site,'callee':name})
            else:
                name = imports.get(dest)
                require(name in ('_memcpy','_memmove','_bzero','___stack_chk_fail'), 'unknown native Text call')
                if name != '___stack_chk_fail':
                    memory.append({**site,'callee':name})
    require(seen == set(ROOTS)|{VALID,WORDS,BLOCK,'payload::valid_utf8'}, 'changed transitive Text callees')
    expected = sorted([(ROOTS[0],'_memcpy'),(ROOTS[1],'_memcpy'),(ROOTS[1],'_memmove'),
                       (ROOTS[2],'_memcpy'),(ROOTS[2],'_memmove'),(VALID,'_memcpy'),(WORDS,'_memcpy')])
    require(sorted((r['caller'],r['callee']) for r in memory)==expected,'missing or unexpected memory site')
    return routines, memory, internal


def dispatch_proofs(lines, name, base, code, sites):
    assign = name == ROOTS[1]
    d,s,n = (19,1,20) if assign else (0,1,3)
    k = (0x58 if assign else 0x2c)//4
    start = base+4*k
    parts = {row['callee']:row for row in sites}
    setup_length = 2 if assign else 1
    ms, mv = (parts[x]['pc']-4*setup_length for x in ('_memcpy','_memmove'))
    equal = base+(0x140 if assign else 0xbc)
    arms=f'(⟨{equal},{ms},{mv},{start+36}⟩ : Arms)'
    label = 'assign' if assign else 'copy'
    op=f'decodeDispatch {start} {d} {s} {n} {code[k:k+9]}'
    args='(⟨dst,src,count⟩ : Args)'
    lines += [
        f'theorem {label}Decoded : {op} = some {arms} := by decide +kernel',
        f'theorem {label}Dispatch (dst src count : Nat) (positive : 0 < count) :',
        f'    (({op}).map (fun r => dispatch r {args}) = some {ms} ↔ Apart dst count src count) ∧',
        f'    (({op}).map (fun r => dispatch r {args}) = some {mv} ↔ dst < src ∧ src < dst+count) := by',
        f'  rw [{label}Decoded]',
        f'  simpa using dispatchDomain {arms} {args} positive (by decide +kernel)',
    ]
    for row in sites:
        j = row['index']
        prefix = code[j-setup_length:j]
        key=label+row['callee'][1:]
        lines += [
            f'theorem {key}Args (dst src count : Nat) (rest : Nat → Nat) :',
            f'    setup {prefix} (fun i => if i = {d} then dst else if i = {s} then src else',
            f'      if i = {n} then count else rest i) = some {args} := by rfl',
        ]
        row['arguments']=['Text storage' if assign else 'output base + cursor','source base','byte count']
        row['admitted'] = ('positive count after validation' if assign else 'positive count') if row['callee']=='_memcpy' else 'unreachable on disjoint Makoto loans'
        row['raw_dispatch'] = 'nonoverlap' if row['callee']=='_memcpy' else 'destination < source < destination + count'
    lines += [
        f'theorem {label}CallDomain (out cap off src size count : Nat) (positive : 0<count)',
        '    (address : out+cap < limit ∧ src+size < limit)',
        '    (fits : off ≤ cap ∧ count ≤ cap-off ∧ count ≤ size) :',
        '    let a : Args := ⟨out+off,src,count⟩',
        f'    ((({op}).map (fun r => dispatch r a) = some {ms}) → CopyDomain a out cap src size) ∧',
        f'    ((({op}).map (fun r => dispatch r a) = some {mv}) → MoveDomain a out cap src size ∧',
        '      a.dst < a.src ∧ a.src < a.dst+a.n) ∧',
        f'    (Apart out cap src size → ({op}).map (fun r => dispatch r a) = some {ms}) := by',
        '  dsimp only',
        f'  obtain ⟨copyIff,moveIff⟩ := {label}Dispatch (out+off) src count positive',
        '  have bound : MoveDomain ⟨out+off,src,count⟩ out cap src size := by',
        '    simp only [MoveDomain, Within] at *; omega',
        '  exact ⟨fun h => ⟨bound,copyIff.mp h⟩, fun h => ⟨bound,moveIff.mp h⟩,',
        '      fun h => copyIff.mpr (subloan _ _ _ _ _ _ h address fits).2⟩',
    ]
    # Mutate the live transfer predicate and the source register of the final MOV.
    if assign:
        mutated=code[k:k+9].copy(); mutated[6] ^= 1
        lines.append(f'theorem wrongAliasBranch : decodeDispatch {start} {d} {s} {n} {mutated} = none := by decide +kernel')
        j=parts['_memcpy']['index']; bad=code[j-2:j].copy(); bad[-1]^=(1<<16)
        lines.append(f'theorem wrongCount : setup {bad} (fun i => i) ≠ some ⟨19,1,20⟩ := by decide +kernel')


def utf_tail(lines,name,base,code,row):
    public = name == VALID
    pre = 2 if public else 5
    frame,slot = (128,96) if public else (160,80)
    call = row['index']; dest=code[call-4]
    label = 'validator' if public else 'words'
    op = f'tailArgs {code[0]} {code[pre]} {dest} sp (src+p) n'
    offsets=[j for j,w in enumerate(code) if w == 0x3cc10434]
    require(len(offsets)==1, 'missing post-indexed vector cursor advance')
    vector = offsets[0]
    ascii_index, = [j for j in range(len(code)-1) if code[j:j+2]==[0x91010021,0xd1010042]]
    require(code[call-10:call-7]==[0xd1004042,0xf1003c5f,code[call-8]] and
            code[call-5]&0xff00001f == 0xb4000002, 'bad tail count or zero guard')
    back=base+4*(call-8)
    require(code[call-8]&0xff00001f==0x54000008, 'bad vector-tail comparison')
    lines += [
        f'theorem {label}VectorBackedge : condTarget {back} {code[call-8]} 8 = some {base+4*(vector-1)} := by decide +kernel',
        f'theorem {label}CursorAdvances : ({code[ascii_index:ascii_index+3]} : List Nat) = [0x91010021,0xd1010042,0xf101005f] ∧',
        f'    ({code[vector]} : Nat) = 0x3cc10434 ∧ ({code[call-10:call-8]} : List Nat) = [0xd1004042,0xf1003c5f] ∧',
        f'    ({code[call-5]} : Nat) &&& 0xff00001f = 0xb4000002 ∧',
        f'    target {base+4*(call-5)} (bits {code[call-5]} 5 19) 19 = some {row["pc"]+20} := by decide +kernel',
        f'theorem {label}TailDomain (src size start stop p n sp : Nat) (walk : Cursor start stop p n)',
        '    (source : start ≤ stop ∧ stop ≤ size ∧ src+size < limit)',
        f'    (stack : {frame} ≤ sp ∧ sp < limit) (loans : Apart (sp-{frame}) {frame} src size)',
        '    (taken : ¬ 15 < n ∧ n ≠ 0) :',
        f'    {op} = some ⟨sp-{frame}+{slot},src+p,n⟩ ∧',
        f'    CopyDomain ⟨sp-{frame}+{slot},src+p,n⟩ (sp-{frame}+{slot}) 16 src size := by',
        '  constructor',
        f'  · change some (⟨sp-{frame}+{frame-16}-{frame-16-slot},src+p,n⟩ : Args) = _',
        f'    rw [show sp-{frame}+{frame-16}-{frame-16-slot} = sp-{frame}+{slot} by omega]',
        f'  · exact tailDomain src size start stop p n sp {frame} {slot} walk source',
        '      ⟨stack.1,stack.2,by decide⟩ loans (by omega)',
    ]
    row.update(arguments=[f'entry SP - {frame} + {slot}','slice base + consumed cursor','remaining bytes, 1..15'],
               admitted='after a full SIMD vector and nonempty short tail' if public else 'on its own valid span; unreachable from text::assign')
    if public:
        lines.append(f'theorem corruptedTailTarget : tailArgs {code[0]} {code[pre]} {dest^0x400} 4096 512 7 ≠ some ⟨4064,512,7⟩ := by decide +kernel')


def successor(start, code, j):
    """Conservative intra-procedure successors; Lean checks closure with Flow.eval."""
    w=code[j]
    if w==0xd65f03c0:
        return []
    if w>>26==5:
        k=j+signed(w%2**26,26)
        return [k] if 0<=k<len(code) else []
    if w&0xff000010==0x54000000 or w&0x7e000000 in (0x34000000,0x36000000):
        width=14 if w&0x7e000000==0x36000000 else 19
        return [j+1,j+signed(w>>5 & ((1<<width)-1),width)]
    return [j+1]


def utf_reach(lines, image, name, base, code, calls):
    public = name==VALID
    label = 'valid' if public else 'word'
    finish = (0x414 if public else 0x3c)//4
    fast = (0x1d8 if public else 0x2c8)//4
    start, end, size = 'first','last','size'
    pre = f'{label}sPrelude' if not public else 'validPrelude'
    count = 19 if public else 15
    code_ref = f'{label}Prefix'
    arg = f'{pre} {base} {code_ref} {start} {end} {size}'
    lines += [f'def {code_ref} : List Nat := {code[:count]}',
              f'theorem {label}EntryRoots (first last size : Nat)']
    if not public:
        lines.append('    (interval : first ≤ last ∧ last ≤ size)')
    lines += [f'    : {arg} = some {base+4*finish} ∨ {arg} = some {base+4*fast} := by',
              '  by_cases under : last < first <;> by_cases over : size < last <;> by_cases empty : last-first = 0',
              f'  all_goals first | omega | simp [{pre}, {code_ref}, condTarget, bits, target, signed, guard, under, over, empty]']
    pending,retained=[finish,fast],set()
    while pending:
        j=pending.pop()
        if j in retained:continue
        require(0<=j<len(code),'bad native edge')
        retained.add(j);pending.extend(successor(base,code,j))
    imports,probes=linkage(image)
    depths,_=annotate(base,code,set(image.starts),imports,probes)
    ranges=[]
    for j in sorted(retained):
        if ranges and ranges[-1][1]==j and depths[ranges[-1][0]]==depths[j]:
            ranges[-1]=(ranges[-1][0],j+1)
        else:
            ranges.append((j,j+1))
    depth=f'{label}Depth'
    expr='none'
    for l,r in reversed(ranges):
        expr=f'if {base+4*l} ≤ pc && pc < {base+4*r} then some {depths[l]} else {expr}'
    lines.append(f'def {depth} (pc : Nat) : Option Nat := {expr}')
    lines.append(f'theorem {label}RootsRetained : {depth} {base+4*finish} = some {depths[finish]} ∧ {depth} {base+4*fast} = some {depths[fast]} := by decide +kernel')
    for l,r in ranges:
        for j in range(l,r,20):
            k=min(j+20,r)
            ws=','.join(f'({w},{d})' for w,d in zip(code[j:k],depths[j:k],strict=True))
            lines += [f'theorem {label}Closure{j} : closedBlock env {depth} {base} {base+4*len(code)} '
                      f'{base+4*j} [{ws}] = true := by decide +kernel']
    for row in calls:
        require(row['index'] not in retained and row['index']>=count,'active UTF-8 fallback call')
        lines += [f'theorem {label}Excluded{row["index"]} : {depth} {row["pc"]} = none := by decide +kernel']
        row.update(admitted='unreachable',domain='all ABI-valid descriptors and all start/end values' if public else 'all start <= end <= descriptor length')
    return len(retained)


def run(image,core,out):
    out = Path(out).resolve(); out.mkdir(parents=True,exist_ok=True)
    routines, memory, internal = inventory(image,core)
    ingested={r['caller']:[] for r in memory}
    for row in memory:
        ingested[row['caller']].append(row)
    # These existing scoped proofs authenticate Core, reconstruct both paths,
    # and check every reached instruction including the prologues and loops.
    copies=out/'copy'; copies.mkdir(exist_ok=True)
    copy_result=copy_proofs(image,core,copies)
    obj=object_proofs(image,core,out/'object',release=True)
    validators=utf8_proofs(image,core,release=True)
    imports,probes=linkage(image)
    lines=['import Flow','import Std.Tactic', 'set_option maxRecDepth 8192','set_option linter.unusedSimpArgs false',
           (HERE/'text_imports.lean.inc').read_text(),'open Norito.Release.TextImports','open Norito.Native.Flow',
           f'def env : Env := ⟨{literal(image.starts)},{literal(imports)},#[],{literal(sorted(probes))}⟩']
    for i,row in enumerate([*memory,*internal]):
        _,code=routines[row['caller']]
        w=code[row['index']]
        if row['transfer']=='tail':
            lines.append(f'theorem target{i} : ({w} : Nat) >>> 26 = 5 ∧ target {row["pc"]} (bits {w} 0 26) 26 = some {row["target"]} := by decide +kernel')
        else:
            lines.append(f'theorem target{i} : blTarget {row["pc"]} {w} = some {row["target"]} := by decide +kernel')
    ctor=ingested['text::empty'][0]
    _,c=routines['text::empty']; j=ctor['index']
    arg=f'emptyArgs {c[0]} {c[8]} {c[9]} {c[j-2]} {c[j-1]} sp result'
    lines += [f'theorem emptyCall (sp result : Nat) (stack : 65584 ≤ sp ∧ sp < limit)',
              '    (dest : result+65544 < limit) (loans : Apart result 65544 (sp-65584) 65584) :',
              f'    {arg} = some ⟨result,sp-65584+8,65535⟩ ∧',
              '    CopyDomain ⟨result,sp-65584+8,65535⟩ result 65544 (sp-65584) 65584 :=',
              '  ⟨rfl,constructorDomain sp result stack dest loans⟩',
              f'theorem changedConstructorCount : emptyArgs {c[0]} {c[8]} {c[9]} {c[j-2]} {c[j-1]^32} '
              '70000 400000 ≠ some ⟨400000,4424,65535⟩ := by decide +kernel']
    ctor.update(arguments=['X8 indirect Text result','entry SP - 65584 + 8','65535'],admitted='all valid indirect result objects')
    for name in ROOTS[1:]:
        dispatch_proofs(lines,name,*routines[name],ingested[name])
    active={}
    for name in (VALID,WORDS):
        utf_tail(lines,name,*routines[name],ingested[name][0])
        active[name]=utf_reach(lines,image,name,*routines[name],[r for r in internal if r['caller']==name])
    delegated, = [r for r in internal if r['caller']=='text::assign']
    ab,ac=routines['text::assign']; k=delegated['index']
    lines += [f'theorem validatorArgs : ({ac[k-4:k]} : List Nat) = [0xaa0003f3,0x910003e0,0xd2800001,0xaa1403e2] := by decide +kernel',
              'theorem validatorSpan (n : Nat) : 0 ≤ n ∧ n ≤ n := by omega',
              f'theorem wrongWordFallthrough : condTarget {routines[WORDS][0]+36} {routines[WORDS][1][9]^1} 3 = none := by decide +kernel']
    delegated.update(admitted='length <= 65535',arguments=['private copied descriptor','0','descriptor length'])
    wrapped, = [r for r in internal if r['caller']=='payload::valid_utf8']
    wb,wc=routines['payload::valid_utf8']
    require(wrapped['index']==6 and wrapped['callee']==VALID, "missing public UTF-8 forwarding call")
    lines += [f'theorem wrapperCallInputs : ({wc[:6]} : List Nat) = [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x910003e0] := by decide +kernel',
              'theorem wrapperDescriptorDomain (sp base size : Nat) (stack : 32 ≤ sp ∧ sp < limit ∧ sp%16=0)',
              '    (src : base+size < limit) (loans : Apart (sp-32) 32 base size) :',
              '    Within (sp-32) 32 (sp-32) 16 ∧ (sp-32)%16=0 ∧ Apart (sp-32) 16 base size ∧',
              '    Within base size base size := by',
              '  simp only [Within,Apart] at *; omega']
    lines += [
        'theorem wrapperMarshal (read : Nat → Nat) (s : Marshal) :',
        f'    marshal read s {wc[:6]} = some (⟨s.sp-32,s.regs 1,s.regs 2⟩,',
        '      (read (s.regs 0),read (s.regs 0+8))) := by',
        '  simp [marshal, marshalOp, subSP, addSP, bits, guard, failure, setNat, List.foldlM] ',
        'theorem assignMarshal (read : Nat → Nat) (s : Marshal) :',
        f'    marshal read s {ac[:7]+ac[k-4:k]} = some (⟨s.sp-48,0,read (s.regs 1+8)⟩,',
        '      (read (s.regs 1),read (s.regs 1+8))) := by',
        '  simp [marshal, marshalOp, subSP, addSP, bits, guard, failure, setNat, List.foldlM]',
        f'theorem assignValidationGuard (n : Nat) : assignCalls {ab+28} {ac[7]} {ac[8]} n = some {ab+56} ↔ n ≤ 65535 := by',
        f'  change (some (if n / 65536 = 0 then {ab+56} else {ab+36}) = some {ab+56}) ↔ _',
        '  simp only [Option.some.injEq]',
        '  split <;> omega',
        'theorem assignDescriptorDomain (sp base size : Nat) (stack : 48 ≤ sp ∧ sp < limit ∧ sp%16=0)',
        '    (src : base+size < limit) (loans : Apart (sp-48) 48 base size) :',
        '    Within (sp-48) 48 (sp-48) 16 ∧ (sp-48)%16=0 ∧ Apart (sp-48) 16 base size ∧',
        '    Within base size base size := by',
        '  simp only [Within,Apart] at *; omega',
    ]
    wrapped.update(admitted='all ABI-valid descriptors and unsigned start/end, including invalid spans',
                   arguments=['private copied descriptor at entry SP - 32','original start','original end'])
    source=out/'TextImportCandidate.lean'; source.write_text('\n'.join(lines)+'\n')
    env=dict(os.environ,LEAN_PATH=str(out))
    for f in [HERE.parent/'Flow.lean',source]:
        subprocess.run(['lean','-j1','-DwarningAsError=true','-R',f.parent,'-o',out/(f.stem+'.olean'),f],env=env,cwd=PIN,check=True)
    subprocess.run(['leanchecker','TextImportCandidate'],env=env,cwd=PIN,check=True)
    report=dict(image_sha256=hashlib.sha256(image.data).hexdigest(),core_structural_sha256=hashlib.sha256(json.dumps(core,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
                proof_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),memory_sites=memory,internal_sites=internal,
                utf8_retained_words=active,scoped_text={**obj,**validators,'text::copy':copy_result},mutation_checks=5,
                hypotheses=['valid disjoint Makoto loans, nonwrapping native object and private stack ranges',
                            'initialized input slice and Darwin ABI preserving callee-saved registers; libSystem memcpy/memmove memory contracts'])
    write_json(out/'text-imports.json',report)
    return report


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):parser.add_argument('--'+key,type=Path,required=True)
    args=parser.parse_args()
    result=run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f'Checked {len(result["memory_sites"])} memory and {len(result["internal_sites"])} internal transfer sites')
