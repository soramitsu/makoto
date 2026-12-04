"""Replay all symbolic SHA finalizer classes and verify their private and result write envelopes."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.guards import guard_site
from sha_bytes import OtherLength, Ptr, bits, scalar
from sha_final import Final, bytes_le, symbolic


class GuardOverlap(ValueError):
    """A store or a callee write range reaches the active canary."""


class Checked(Final):
    def __init__(self, image, imports, site, events):
        super().__init__(image, imports)
        self.site = site
        self.slot = site['fp_offset'] - site['frameDepth']
        self.saved = False
        self.loaded = False
        self.events = events
        self.calling = False

    def cut(self, addr, code, pc):
        self.pc = addr + 4*pc
        return super().cut(addr, code, pc)

    def event(self, p, size, kind):
        require(isinstance(p,Ptr) and p.region in ('stack','out'), 'unaccounted finalizer destination')
        if p.region == 'stack':
            require(self.sp <= p.offset <= p.offset+size <= 0, 'unowned stack write')
            if size and p.offset < self.slot+8 and self.slot < p.offset+size:
                raise GuardOverlap(f'{kind} at {self.pc:#x}: [{p.offset},{p.offset+size}) '
                                   f'intersects guard [{self.slot},{self.slot+8})')
        else:
            require(0 <= p.offset <= p.offset+size <= self.regions['out'], 'unowned output write')
        self.events.add((self.pc, kind, p.region, p.offset, size))

    def io(self, p, n, value=None):
        if self.pc==self.site['save']+12 and value is not None:
            require(value==Ptr('guard-value') and p==Ptr('stack',self.slot) and n==8,
                    'canary store mismatch')
            self.saved=True
        elif value is not None and self.saved and not self.loaded and not self.calling:
            self.event(p,n,'store')
        if self.pc==self.site['checkAt']+12*self.site['reversed_loads'] and value is None:
            require(p==Ptr('stack',self.slot) and n==8 and self.saved, 'canary reload mismatch')
            self.loaded=True
        return super().io(p,n,value)

    def call(self, target):
        require(self.saved and not self.loaded, 'callee outside protected interval')
        if self.imports.get(target)=='_bzero':
            self.event(self.reg[0],scalar(self.reg[1]),'bzero')
        else:
            require(target==self.compressor,'unmodeled finalizer call')
            self.event(self.reg[0],self.width//2,'compress')
        self.calling=True
        try:
            super().call(target)
        finally:
            self.calling=False


def replay(img,imports,base,raw,site,callee,width,tag,residue,valid,events):
    s=Checked(img,imports,site,events)
    s.width,s.compressor=width,callee
    wide=width==128
    cap=[48,64,28,32][tag] if wide else 32
    k=width.bit_length()-1
    low=bits(residue,k)+tuple(('low',i) for i in range(k,64))
    ctx=(bytes_le(tag,4)+symbolic('padding',4) if wide else []) + symbolic('state',width//2) + symbolic('block',width) + bytes_le(low,8)
    if wide:
        ctx+=symbolic('high',8)
    s.reg[0]=s.region('ctx',ctx)
    result=s.region('out',symbolic('initial',cap),mutable=True)
    if wide:
        s.reg[1]=s.region('desc',bytes_le(result,8)+bytes_le(cap if valid else OtherLength(cap),8))
        if not valid:
            s.regions['out']=0
    else:
        s.reg[8]=result
    s.run(base,raw)
    require(s.saved and s.loaded, 'finalizer bypassed save/load')
    return s.seen


def run(image,core,out):
    out=Path(out).resolve(); out.mkdir(parents=True,exist_ok=True)
    entries=image.core_entries(core)
    imports,probes=linkage(image)
    fail,=[a for a,i in imports.items() if i=='___stack_chk_fail']
    cookie,=[a for a,i in image.bind_names.items() if i==('___stack_chk_guard',1,0)]
    source=['import Lean','set_option linter.unusedVariables false',(HERE/'guard_indirect_final.lean.inc').read_text(),
            'open Norito.Release.FinalGuard']
    rows=[]
    mutation=None
    for mod,width in [('sha2',64),('sha512',128)]:
        ids={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']==mod}
        base,raw=entries[ids['finalize']]
        callee=entries[ids['compress']][0]; data=words(raw)
        depths,_=annotate(base,data,set(image.starts),imports,probes)
        site=guard_site(image,base,data,depths,fail,cookie)
        depth=max(depths); slot=site['fp_offset']-site['frameDepth']
        seen=set(); cases=[]
        for tag,cap in enumerate([32] if width==64 else [48,64,28,32]):
            events=set()
            for r in range(width):
                seen.update(replay(image,imports,base,raw,site,callee,width,tag,r,True,events))
            if width==128:
                # Wrong-width returns do not read the low counter. Check that a
                # fully symbolic wrong width reaches no protected call or result.
                failed=set()
                for r in range(width):
                    seen.update(replay(image,imports,base,raw,site,callee,width,tag,r,False,failed))
                require(all(kind=='store' and obj=='stack' for _,kind,obj,_,_ in failed),'wrong-length side effect')
                events.update(failed)
            envelopes={}
            for pc,kind,obj,off,n in events:
                key=(pc,kind,obj)
                lo,hi=envelopes.get(key,(off,off+n))
                envelopes[key]=min(lo,off),max(hi,off+n)
            windows=[dict(pc=pc,kind=kind,region=obj,offset=lo,size=hi-lo)
                     for (pc,kind,obj),(lo,hi) in sorted(envelopes.items())]
            terms=','.join(f'⟨.{"stack" if w["region"]=="stack" else "result"},{w["offset"]},{w["size"]}⟩' for w in windows)
            name=f'{mod}_{tag}'
            source.extend([
                f'def windows_{name} : List Window := [{terms}]',
                f'theorem safe_{name} : windows_{name}.all (safe {depth} {cap} ({slot})) = true := by decide +kernel',
                f'theorem protected_{name} (top result : Int) (before after : Memory)',
                f'    (disjoint : result+{cap} ≤ top-{depth} ∨ top ≤ result)',
                f'    (writes : Trace top result {depth} windows_{name} before after) :',
                f'    ∀ j : Int, 0 ≤ j → j < 8 → after (top+({slot})+j) = before (top+({slot})+j) :=',
                f'  intact (by decide +kernel) disjoint safe_{name} writes',
            ])
            cases.append(dict(tag=tag,output_bytes=cap,valid_residues=width,arbitrary_wrong_width=width==128,
                              windows=windows,distinct_write_ranges=len(events)))
        require(set(range(len(data)))-seen=={(site['failure']-base)//4},'uncovered finalizer code')
        zero,=[w for w in windows if w['kind']=='bzero']
        end=(zero['pc']-base)//4
        prefix=data[end-(9 if width==64 else 10):end]
        operands=','.join(map(str,prefix))
        dest=zero['pc']+(data[end] % (1 << 26))*4
        require(data[end]>>26==37 and imports[dest]=='_bzero','unbound bzero target')
        source.extend([
            f'theorem paddingDecode_{mod} : padBounds [{operands}] = some ({width-1},{width//2}) := by decide +kernel',
            f'theorem paddingTarget_{mod} : ({data[end]} : Nat) = 37*2^26 + ({dest}-{zero["pc"]})/4 := by decide +kernel',
            f'theorem paddingSafe_{mod} (n : BitVec 64) : paddingSafe {depth} ({slot}) {width-1} {width//2}',
            f'    ⟨n.toNat%{width}, Nat.mod_lt _ (by decide)⟩ = true := by',
            f'  have finite : ∀ r : Fin {width}, paddingSafe {depth} ({slot}) {width-1} {width//2} r = true := by decide +kernel',
            f'  exact finite _',
        ])
        if width==64:
            pc=zero['pc']-8; idx=(pc-base)//4; original=data[idx]
            require(original==0x91000500,'changed bzero address instruction')
            changed=0xd10003a0 | (-site['fp_offset']<<10)
            mutated=bytearray(raw); struct.pack_into('<I',mutated,4*idx,changed)
            try:
                replay(image,imports,base,mutated,site,callee,width,0,width-9,True,set())
            except GuardOverlap as exc:
                mutation=dict(pc=pc,call=zero['pc'],original=original,changed=changed,reason=str(exc))
            require(mutation is not None,'bzero into guard survived')
            source.append(f'theorem mutatedBzeroOverlaps : safe {depth} 32 ({slot}) '
                          f'⟨.stack, (-{site["frameDepth"]} : Int)-((({changed} : Nat) >>> 10)%4096 : Nat),8⟩ = false := by decide +kernel')
        rows.append(dict(name=mod+'::finalize',slot=slot,depth=depth,cases=cases))
    src=out/'FinalGuard.lean'; src.write_text('\n'.join(source)+'\n')
    env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',src.with_suffix('.olean'),src],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker',src.stem],cwd=PIN,env=env,check=True)
    report=dict(image_sha256=sha(image.data),proposal_sha256=sha(src.read_bytes()),entries=rows,mutation=mutation,
                assumptions=['Darwin private stack and declared result are disjoint and valid',
                             'Darwin bzero writes within its argument range; certified compressors write state and private stack'])
    write_json(out/'final-guards.json',report)
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): p.add_argument('--'+k,type=Path,required=True)
    args=p.parse_args()
    print(len(run(Image(args.image),json.loads(args.core.read_bytes()),args.out)['entries']),'guarded finalizers')
