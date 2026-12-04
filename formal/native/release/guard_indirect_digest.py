"""Bind the arbitrary-length streaming loops, outgoing loans and remaining stores of all guarded SHA digest wrappers."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.compose_sha import offset
from release.guards import guard_site
from release.guard_indirect_final import GuardOverlap
from sha_bytes import Ptr
from sha_digest import Digest
from sha_final import bytes_le


class ProtectedDigest(Digest):
    def __init__(self,img,imports,gs,depth,events):
        super().__init__(img,imports)
        self.guard=gs;self.depth=depth;self.events=events
        self.slot=gs['fp_offset']-gs['frameDepth']
        self.saved=False;self.loaded=False;self.abstract=None

    def record(self,pc,p,size,kind):
        require(isinstance(p,Ptr) and p.region in ('stack','out'),'unbound digest write')
        if p.region=='stack':
            require(self.sp<=p.offset<=p.offset+size<=0,'digest stack write out of bounds')
            if size and p.offset<self.slot+8 and self.slot<p.offset+size:
                raise GuardOverlap(f'{kind} at {pc:#x} overlaps guard [{self.slot},{self.slot+8})')
        else:
            require(0<=p.offset<=p.offset+size<=self.regions['out'],'digest output write out of bounds')
        self.events.add((pc,kind,p.region,p.offset,size))

    def io(self,p,n,value=None):
        if value is not None and self.pc==self.guard['save']+12:
            require(p==Ptr('stack',self.slot) and n==8 and value==Ptr('guard-value'),'wrong saved canary')
            self.saved=True
        elif value is not None and self.saved and not self.loaded:
            if self.abstract is None:
                self.record(self.pc,p,n,'store')
            else:
                self.abstract.append((p,n))
        if value is None and self.pc==self.guard['checkAt']+12*self.guard['reversed_loads']:
            require(self.saved and p==Ptr('stack',self.slot) and n==8,'wrong checked canary')
            self.loaded=True
        return super().io(p,n,value)

    def cut(self,base,code,pc):
        self.pc=base+4*pc
        if code[pc]&0xff000000!=0xb4000000:
            return super().cut(base,code,pc)
        require(self.saved and not self.loaded and self.sp==-self.depth,'loop outside protected frame')
        self.abstract=[]
        try:
            stop=super().cut(base,code,pc)
            require(stop is not None and self.masked,'digest requires bounded masked block index')
            call=stop-3
            require(code[call]>>26==37 and base+4*(call+signed(code[call]%2**26,26))==self.compressor,
                    'wrong loop compressor')
            require(code[call-8] in (0x92401509,0x92401909) and code[call-6]&0xffe0fc1f==0x3820680a,
                    'indexed byte store is not guarded by the checked mask')
            sf=-self.guard['frameDepth']
            state=Ptr('stack',offset(code[call-2],self.depth,sf))
            block=Ptr('stack',offset(code[call-1],self.depth,sf))
            sizes=[(state,self.width//2),(block,self.width)]
            actual=[(Ptr(p.region,p.offset+i),1) for p,n in sizes for i in range(n)] if not self.empty else []
            require(actual==self.abstract,'summary writes differ from complete compressor/block loans')
            if not self.empty:
                self.record(base+4*call,state,self.width//2,'stream compressor')
                self.record(base+4*(call-6),block,self.width,'indexed stream byte')
            self.loop_mask=(base+4*(call-8),code[call-8],base+4*(call-6),code[call-6],block.offset)
            return stop
        finally:
            self.abstract=None

    def call(self,target):
        require(self.saved and not self.loaded and self.sp==-self.depth and target==self.finalizer,
                'unguarded digest finalizer')
        p=self.destination if self.wide else self.reg[8]
        n=(len(self.original) if self.good else 0) if self.wide else 32
        if n:
            self.record(self.pc,p,n,'finalizer')
        else:
            self.record(self.pc,Ptr('stack',-self.depth),0,'finalizer private stack only')
        self.abstract=[]
        try:
            super().call(target)
            require(self.abstract==[(Ptr(p.region,p.offset+i),1) for i in range(n)],'callee output domain changed')
        finally:
            self.abstract=None


def run(image,core,out):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    entries=image.core_entries(core)
    names={'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):(i,a,raw) for i,(a,raw) in entries.items()}
    imports,probes=linkage(image)
    cookie,=[a for a,v in image.bind_names.items() if v==('___stack_chk_guard',1,0)]
    terminal,=[a for a,v in imports.items() if v=='___stack_chk_fail']
    src=['import Lean','set_option linter.unusedVariables false',(HERE/'guard_indirect_final.lean.inc').read_text(),
         'open Norito.Release.FinalGuard',
         'def maskWidth (w store : Nat) : Option Nat := do',
         '  guard (w &&& 0xffff03ff == 0x92400109 && store &&& 0xffe0fc1f == 0x3820680a && (store >>> 16)%32 == 9)',
         '  let k := ((w >>> 10)%64)+1','  guard (k < 64)','  return 2^k']
    rows=[]
    for full in ('sha2::digest','sha2::digest224','sha512::digest','sha256::schema_hash'):
        fid,base,raw=names[full];f=core['fns'][fid]
        mod,name=full.split('::');wide=mod=='sha512'
        family='sha512' if wide else 'sha2'
        code=words(raw);depths,_=annotate(base,code,set(image.starts),imports,probes)
        gs=guard_site(image,base,code,depths,terminal,cookie);depth=max(depths)
        slot=gs['fp_offset']-gs['frameDepth']
        groups=[];mut=None
        for tag in range(4 if wide else 1):
            for good in (True,False) if wide else (True,):
                events=set()
                for empty in (False,True):
                    for above in (False,True) if name=='digest224' else (False,):
                        d=ProtectedDigest(image,imports,gs,depth,events)
                        d.init_case(core,f,tag,empty,good)
                        d.out_above=above; d.compressor=names[family+'::compress'][1];d.finalizer=names[family+'::finalize'][1]
                        if not good:d.regions['out']=0
                        d.run(base,raw)
                        require(d.saved and d.loaded and d.loop and d.finished,'incomplete wrapper control paths')
                        d.regions['out']=len(d.original)
                        result=bytes_le(d.reg[0],8)+bytes_le(d.reg[1],8) if name=='schema_hash' else d.bytes_at(d.destination,len(d.original))
                        require(result==(d.finishbytes[:len(d.original)] if good else d.original),'wrapper changed source output')
                        if wide:require(d.reg[0]==int(good),'incorrect success bit')
                key=f'd{fid}_{tag}_{int(good)}'
                cap=len(d.original) if name!='schema_hash' and good else 0
                wins=sorted({('result' if obj=='out' else 'stack',off,n) for _,_,obj,off,n in events})
                terms=','.join(f'⟨.{obj},{off},{n}⟩' for obj,off,n in wins)
                maskpc,mask,storepc,store,block=d.loop_mask
                src += [f'theorem mask_{key} : maskWidth {mask} {store} = some {d.width} := by decide +kernel',
                        f'theorem index_{key} (cursor : BitVec 64) :',
                        f'    let dest := ({block} : Int)+(cursor.toNat%{d.width} : Nat)',
                        f'    (-{depth} : Int) ≤ dest ∧ dest+1 ≤ {slot} ∨ ({slot} : Int)+8 ≤ dest ∧ dest+1 ≤ 0 := by',
                        f'  have := Nat.mod_lt cursor.toNat (by decide : 0 < {d.width}); dsimp; omega',
                        f'def ws_{key} : List Window := [{terms}]',
                        f'theorem safe_{key} : ws_{key}.all (safe {depth} {cap} ({slot})) = true := by decide +kernel',
                        f'theorem kept_{key} (top result : Int) (old new : Memory)']
                if cap:
                    src += [f'    (disjoint : result+{cap} ≤ top-{depth} ∨ top ≤ result) (tr : Trace top result {depth} ws_{key} old new) :',
                            f'    ∀ j : Int, 0 ≤ j → j<8 → new (top+({slot})+j)=old (top+({slot})+j) :=',
                            f'  intact (by decide +kernel) disjoint safe_{key} tr']
                else:
                    src += [f'    (tr : Trace top top {depth} ws_{key} old new) :',
                            f'    ∀ j : Int, 0 ≤ j → j<8 → new (top+({slot})+j)=old (top+({slot})+j) :=',
                            f'  intact (by decide +kernel) (Or.inr (by omega)) safe_{key} tr']
                groups.append(dict(tag=tag,accepted_width=good,result_write_bytes=cap,
                                   writes=[dict(pc=p,kind=k,region=s,offset=o,size=n) for p,k,s,o,n in sorted(events)]))
        if full=='sha2::digest':
            callpc,=[p for p,k,s,_,_ in events if k=='finalizer']
            callidx=(callpc-base)//4
            candidates=[k for k in range(callidx-3,callidx) if code[k]&0xffc003ff in (0xd10003a8,0x910003e8)]
            # This wrapper normally forwards the external hidden result in X8;
            # replace its MOV X8,Xsaved just before the finalizer BL.
            candidates.extend(k for k in range(callidx-3,callidx) if code[k]&0xffe0ffff==0xaa0003e8)
            k,=candidates;changed=0xd10003a8 | ((-gs['fp_offset'])<<10)
            altered=bytearray(raw);struct.pack_into('<I',altered,k*4,changed)
            d=ProtectedDigest(image,imports,gs,depth,set());d.init_case(core,f,0,True,True)
            d.out_above=False;d.compressor=names['sha2::compress'][1];d.finalizer=names['sha2::finalize'][1]
            try:d.run(base,altered)
            except GuardOverlap as exc:mut=dict(pc=base+4*k,original=code[k],changed=changed,call=callpc,reason=str(exc))
            require(mut is not None,'redirected digest result escaped')
            src.append(f'theorem changedFinalLoan : safe {depth} 32 ({slot}) ⟨.stack,-({gs["frameDepth"]} : Int)-((({changed} : Nat) >>> 10)%4096 : Nat),32⟩ = false := by decide +kernel')
        rows.append(dict(name=full,slot=slot,depth=depth,cases=groups,mutation=mut))
    p=out/'GuardDigest.lean';p.write_text('\n'.join(src)+'\n')
    env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',p.with_suffix('.olean'),p],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker',p.stem],cwd=PIN,env=env,check=True)
    rpt=dict(image_sha256=sha(image.data),source_sha256=sha(p.read_bytes()),entries=rows,
             assumptions=['private stack, valid ABI input/output and known compressor/finalizer writable regions'])
    write_json(out/'digest-guards.json',rpt)
    return rpt


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): p.add_argument('--'+k,type=Path,required=True)
    a=p.parse_args()
    print(len(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['entries']),'SHA digest guards checked')
