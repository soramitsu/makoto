"""Check the complete writable footprints of the guarded release frame fixtures."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, annotate, linkage, words
from frame_closed import scalar
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack
from release.checksum_domains_fixtures import Caller
from release.checksum_domains import HELPER
from release.guards import guard_site


class Overlap(ValueError):
    """An actual store or a permitted callee write overlaps a saved canary."""


class Guarded(Caller):
    def __init__(self, image, ids, site):
        super().__init__(image, ids)
        self.site = site
        self.spill = site['fp_offset']-site['frameDepth']
        self.observed = {}
        self.footprints = []
        self.callsites = []
        self.in_call = False
        self.saved_guard = False

    def record(self, offset, size, kind):
        require(self.sp.offset <= offset <= offset+size <= 0, 'write lies outside the live private frame')
        if size and offset < self.spill+8 and self.spill < offset+size:
            raise Overlap(f'{kind} at {self.current_pc:#x}: [{offset},{offset+size}) intersects '
                          f'guard [{self.spill},{self.spill+8})')
        self.footprints.append(dict(pc=self.current_pc,kind=kind,below_sp=-offset,size=size))

    def access(self, addr, size, value=None):
        if value is not None:
            pc=self.current_pc
            if pc == self.site['save']+12:
                require(isinstance(addr,Stack) and addr.offset==self.spill and size==8 and value==self.canary,
                        'fixture stored another word at the canary site')
                self.saved_guard=True
            elif self.site['save']+12 < pc <= self.site['branch']:
                require(self.saved_guard and isinstance(addr,Stack),'unbound post-save write')
                if not self.in_call:
                    self.record(addr.offset,size,'caller store')
        return super().access(addr,size,value)

    def call(self, target):
        callee=self.ids.get(target)
        require(self.sp.offset == -self.site['allocation'], 'callee has a different incoming stack bound')
        require(self.saved_guard,'fixture called before preserving its canary')
        if callee=='crc':
            require(scalar(self.get(0))==0, 'CRC helper needs a writable destination')
            # Retain the effect even for a zero-length caller loan: the CRC
            # implementation may use its own stack below the incoming SP.
            bounds=None
            self.record(self.sp.offset,0,'callee crc (private stack only)')
        elif callee in ('inspect_header','inspect_header_bounded'):
            slot=self.get(8)
            require(isinstance(slot,Stack),'unexpected Header return buffer')
            bounds=(slot.offset,32)
        elif callee in ('write_word','write_header','write_frame'):
            bounds=self.descriptor(0)
        else:
            raise ValueError('unknown writable effect')
        if bounds:
            self.record(*bounds,'callee '+callee)
        self.callsites.append(dict(pc=self.current_pc,target=target,callee=callee,writable=bounds))
        self.in_call=True
        try:
            super().call(target)
        finally:
            self.in_call=False


def changed_return_slot(image, ids, site, trace):
    inspector=next(c for c in trace.callsites if c['callee'] in ('inspect_header','inspect_header_bounded'))
    sym=site['symbol']
    base, code=image.symbol(sym)
    data=words(code)
    idx=(inspector['pc']-base)//4
    # Corrupt the actual SUB X8,X29,#imm at the last indirect-result setup.
    setup=next(j for j in range(idx-1,-1,-1) if data[j]&0xffc003ff==0xd10003a8)
    original=data[setup]
    replacement=(original & ~(4095<<10)) | (-site['fp_offset']<<10)
    require(original != replacement,'mutation did not alter the decoded stack address')
    mutated=bytearray(code)
    struct.pack_into('<I',mutated,4*setup,replacement)
    class Changed:
        def symbol(self, name):
            return (base,bytes(mutated)) if name==sym else image.symbol(name)
        def __getattr__(self, name):
            return getattr(image,name)
    try:
        Guarded(Changed(),ids,site).check(sym)
    except Overlap as exc:
        return dict(pc=base+4*setup,call=inspector['pc'],original=original,mutated=replacement,
                    reason=str(exc),frame_depth=site['frameDepth'],fp_offset=site['fp_offset'])
    raise ValueError('overlapping Header result slot survived')


def frame_fixtures(image,core,out):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    entries=image.core_entries(core)
    ids={a:core['fns'][i]['name']['name'] for i,(a,_) in entries.items()
         if core['fns'][i]['name']['module']=='frame'}
    ids[image.address(HELPER)]='crc'
    imports,probes=linkage(image)
    terminal,=[a for a,s in imports.items() if s=='___stack_chk_fail']
    slot,=[a for a,s in image.bind_names.items() if s==('___stack_chk_guard',1,0)]
    source=['import Lean', 'set_option linter.unusedVariables false','set_option maxRecDepth 16384',
            (HERE/'guard_indirect.lean.inc').read_text(),'open Norito.Release.GuardWrites']
    rows=[]
    mutation=None
    for i,(base,raw) in entries.items():
        fn=core['fns'][i]
        if not fn['test'] or fn['name']['module']!='frame':
            continue
        require(not any(fn[k] for k in ('params','requires','effects')) and fn['ret']=='Unit','closed Unit required')
        code=words(raw)
        depths,_=annotate(base,code,set(image.starts),imports,probes)
        site=guard_site(image,base,code,depths,terminal,slot)
        if site is None:
            require(fn['name']['name'] == 'segmented_checksum_has_identical_crc_across_each_join'
                    and code == [0x52800000, 0xd65f03c0], 'unrecognized unguarded frame fixture')
            continue
        site['allocation']=max(depths)
        fx=Guarded(image,ids,site)
        source.append(fx.check(site['symbol']))
        require(fx.saved_guard and (site['symbol'],(site['branch']-base)//4) in fx.seen
                and (site['symbol'],(site['failure']-base)//4) not in fx.seen,
                'unproved fixture guard outcome')
        frame=max(depths); guard=-fx.spill
        ranges=','.join(f'⟨{p["below_sp"]},{p["size"]}⟩' for p in fx.footprints)
        source+= [
            f'def effects{i} : List Range := [{ranges}]',
            f'theorem safe{i} : effects{i}.all (fun r => fits {frame} r && misses {guard} r) = true := by decide +kernel',
            f'theorem preserved{i} (sp : Nat) (stack : {frame} ≤ sp) (before after : Mem)',
            f'    (body : Effects sp {frame} effects{i} before after) :',
            f'    ∀ j, j < 8 → after (sp-{guard}+j) = before (sp-{guard}+j) :=',
            f'  intact sp {frame} {guard} stack (by decide +kernel) body safe{i}',
        ]
        for j,c in enumerate(fx.callsites):
            pc=c['pc']; w=code[(pc-base)//4]; imm=(c['target']-pc)//4%2**26
            source.append(f'theorem called{i}_{j} : ({w} : Nat) = 37 * 2^26 + {imm} := by decide +kernel')
        caller='frame::'+fn['name']['name']
        rows.append(dict(name=caller,start=base,frame_depth=frame,canary_below_entry_sp=guard,
                         body_write_ranges=fx.footprints,calls=fx.callsites))
        if caller=='frame::rejects_malformed_frames':
            mutation=changed_return_slot(image,ids,site,fx)
    require(len(rows)==5+int('inspect_header_bounded' in ids.values()) and mutation is not None,
            'missing frame canary evidence')
    g=mutation['frame_depth']-mutation['fp_offset']
    source.extend([
        'def returnedHeader (w fpBelowSP : Nat) : Option Range :=',
        '  if w &&& 0xffc003ff = 0xd10003a8 then some ⟨fpBelowSP + ((w >>> 10)%4096),32⟩ else none',
        f'theorem genuineOverlap : (returnedHeader {mutation["mutated"]} {mutation["frame_depth"]}).map (misses {g}) = some false := by decide +kernel',
        f'theorem originalSeparated : (returnedHeader {mutation["original"]} {mutation["frame_depth"]}).map (misses {g}) = some true := by decide +kernel',
    ])
    f=out/'FrameGuardEffects.lean'; f.write_text('\n'.join(source)+'\n')
    env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',out,'-o',f.with_suffix('.olean'),f],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker',f.stem],cwd=PIN,env=env,check=True)
    report=dict(image_sha256=sha(image.data),proposal_sha256=sha(f.read_bytes()),entries=rows,
                mutation=mutation,assumptions=['valid private stack, stable process guard, returning Darwin ABI',
                'above incoming SP, certified frame callees confine writes to their exclusive buffer or hidden result; CRC with null output is read-only'])
    write_json(out/'frame-guards.json',report)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'): parser.add_argument('--'+k,type=Path,required=True)
    args=parser.parse_args()
    report=frame_fixtures(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f'Checked {len(report["entries"])} closed frame fixtures')
