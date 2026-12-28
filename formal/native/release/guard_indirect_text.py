"""Compose both linked Text zeroing loops, Darwin copies, suffix stores and callee loans with their guards."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release import text_fixture_progress as fixtures
from release.guards import guard_site
from text_object import run as text_object
from utf8 import Routine


def word_window(w,d,fp,x19):
    rn=w>>5&31
    if rn not in (19,29,31): return None
    region,base={19:x19,29:('stack',-fp),31:('stack',-d)}[rn]
    op=w&0xffc00000
    if op==0xa9000000: off,n=8*signed(w>>15&127,7),16
    elif w&0xffe00c00==0xf8000000: off,n=signed(w>>12&511,9),8
    elif op in (0x39000000,0x79000000,0xbd000000):
        n={0x39000000:1,0x79000000:2,0xbd000000:4}[op]
        off=(w>>10&4095)*n
    else: return None
    return region,base+off,n


def literal(win):
    region,off,n=win
    return f'⟨.{region},{off},{n}⟩'


def emitted_store(w):
    op=w>>22&3
    return ((w&0x3a000000==0x28000000 and op%2==0) or
            (w&0x3b000000 in (0x39000000,0x38000000) and (op==0 or op==2 and w>>26&1==1)))


def finish(image,core,out,domain):
    out=Path(out).resolve()
    require(domain['image_sha256']==sha(image.data),'Text fixture proof used another binary')
    named={'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):(i,a,words(raw))
           for i,(a,raw) in image.core_entries(core).items()}
    imports,probes=linkage(image); terminal,=[a for a,s in imports.items() if s=='___stack_chk_fail']
    cookie,=[a for a,s in image.bind_names.items() if s==('___stack_chk_guard',1,0)]
    src=['import TextObjectCandidate','import TextFixtureDomains','set_option linter.unusedVariables false',
         (HERE/'guard_indirect_final.lean.inc').read_text(),(HERE/'guard_indirect_text.lean.inc').read_text(),
         'open Norito.Release.TextGuard Norito.Release.FinalGuard']
    rows=[]
    for name,fix in [('text::empty',False),(fixtures.TEXT,True)]:
        key='fixture' if fix else 'publicText'
        _,base,code=named[name]
        depths,_=annotate(base,code,set(image.starts),imports,probes)
        site=guard_site(image,base,code,depths,terminal,cookie)
        d=max(depths); fp=site['frameDepth']; g=site['fp_offset']-fp
        ml=0xb0 if fix else 0x9c
        j=ml//4
        end=(site['checkAt']-base)//4
        require(all(h==d for h in depths[(site['save']-base)//4+3:end]),'unstable protected stack depth')
        target=base+ml+4*signed(code[j]%2**26,26)
        require(code[j]>>26==37 and imports[target]=='_memcpy','changed protected memcpy')
        offset=0x10048 if fix else 8
        scratch=('stack',offset-d,65535)
        dst=('stack',64-d,65535) if fix else ('result',0,65535)
        x19=(dst[0],dst[1]+65535)
        r=Routine(base,image.read(base,len(code)*4))
        if fix:
            init='fixtureStores'; cover='fixtureCover'
            m,=domain['memory_sites']
            require((m['destination_offset'],m['source_offset'],m['bytes'],m['frame'],m['pc'])==
                    (64,offset,65535,d,base+ml),'fixture memcpy geometry mismatch')
            r.fixed(0x48,[0x529fffea,0x910103eb,0x8b0a0173])
        else:
            init='intervals';cover='total'
            r.fixed(0x28,[0xaa0803e0]);r.fixed(0x3c,[0x529fffe8,0x8b080013,0x910023e9])
            r.fixed(0x94,[0x910023e1,0x529fffe2])
        first=(0x60 if fix else 0x58)//4
        expected=[first+i for i in range(4)]+[(p+(8 if fix else 0))//4 for p in (0x74,0x7c,0x80,0x84,0x88,0x8c,0x90)]
        pre=(site['save']-base)//4+4
        require([k for k in range(pre,j) if emitted_store(code[k])]==expected,'unaccounted Text zero store')
        src += [f'theorem {key}EveryZero : ∀ p ∈ {init}, 0 ≤ p.1 ∧ p.1+p.2 ≤ 65535 := (contained {cover}).2']
        rowspec=[{'pc':base+4*k,'kind':'zero store','window':scratch} for k in expected]
        rowspec.append({'pc':base+ml,'kind':'_memcpy','window':dst})
        extra={rec['pc']:rec for rec in domain['sites'] if rec['caller']==name}
        live19=True
        for k in range(j+1,end):
            w=code[k];pc=base+4*k
            if w>>26==37:
                rec=extra.pop(pc)
                require(rec['target']==pc+4*signed(w%2**26,26) and rec['frame']==d,'callee effect mismatch')
                if rec['callee']==fixtures.UTF:
                    window=('stack',-d,0)
                else:
                    require(rec['callee']==fixtures.WRITE,'unmodeled Text call')
                    window=('stack',rec['data']-d,rec['bytes'])
                rowspec.append({'pc':pc,'kind':rec['callee'],'window':window})
            elif emitted_store(w):
                win=word_window(w,d,fp,x19)
                require(win and (w>>5&31!=19 or live19),'unaccounted suffix write')
                src.append(f'theorem store{pc} : suffixStore {w} {d} {fp} {literal((*x19,0))} = some {literal(win)} := by decide +kernel')
                rowspec.append({'pc':pc,'kind':'suffix store','window':win})
            elif w%32==19 and w==0x52800093:
                live19=False
            # Each actual suffix is independently replayed by text_object or
            # closed_text. X19 is held across calls and only reassigned once.
            elif w%32==19 and w>>26!=5:
                raise ValueError('unexpected X19 reassignment')
        require(not extra,'unvisited caller obligations')
        allwins=sorted({r['window'] for r in rowspec})
        cap=0 if fix else 65544
        src += [f'def permitted_{key} : List Window := ['+','.join(literal(w) for w in allwins)+']',
                f'theorem safe_{key} : permitted_{key}.all (safe {d} {cap} ({g})) = true := by decide +kernel']
        if fix:
            src += [f'theorem protected_{key} (top : Int) (before after : Norito.Release.FinalGuard.Memory)',
                    f'    (effects : Trace top top {d} permitted_{key} before after) :',
                    f'    ∀ j : Int, 0 ≤ j → j<8 → after (top+({g})+j)=before (top+({g})+j) :=',
                    f'  intact (by decide +kernel) (Or.inr (by omega)) safe_{key} effects']
        else:
            src += [f'theorem protected_{key} (top result : Int) (before after : Norito.Release.FinalGuard.Memory)',
                    f'    (valid : result+{cap} ≤ top-{d} ∨ top ≤ result) (effects : Trace top result {d} permitted_{key} before after) :',
                    f'    ∀ j : Int, 0 ≤ j → j<8 → after (top+({g})+j)=before (top+({g})+j) :=',
                    f'  intact (by decide +kernel) valid safe_{key} effects']
        row=dict(name=name,depth=d,slot=g,zero_store_instructions=len(expected),writes=rowspec)
        if fix:
            # Redirect STUR X8,[X19,#1] to X29-40, still inside the live frame.
            k,=[k for k in range(j+1,end) if code[k]==0xf8001268 and k==(0x10c//4)]
            updated=0xf8000008 | (29<<5) | ((site['fp_offset']%512)<<12)
            src.append(f'theorem changedSuffixHits : (suffixStore {updated} {d} {fp} {literal((*x19,0))}).map '
                       f'(safe {d} 0 ({g})) = some false := by decide +kernel')
            row['mutation']=dict(pc=base+k*4,word=code[k],replacement=updated,
                                 outcome='8-byte in-bounds write to the saved canary')
        rows.append(row)
    p=out/'TextGuard.lean';p.write_text('\n'.join(src)+'\n')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,out/'domains',out/'object',PIN/'.lake/build/lib/lean'])))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',p.with_suffix('.olean'),p],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker',p.stem],cwd=PIN,env=env,check=True)
    report=dict(image_sha256=sha(image.data),source_sha256=sha(p.read_bytes()),entries=rows,
                assumptions=['Darwin writable private stack and valid disjoint hidden Text result; bound memcpy, validator and writer footprints'])
    write_json(out/'text-guards.json',report)
    return report


def run(image,core,out):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    text_object(image,core,out/'object',release=True)
    return finish(image,core,out,fixtures.run_domains(image,core,out/'domains'))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args()
    print(len(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['entries']),'Text guards checked')
