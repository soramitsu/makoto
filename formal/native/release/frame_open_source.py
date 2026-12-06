"""Bind open_frame's indirect Option result to its signed source predicate."""
import argparse
import json
import re
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms,boolean,num,typename
from frame_read import Reader,bind
from macho import require
from release.checksum_domains import cases
from release.header_writer import sat_module


def native(image,core):
    symbols,ids=bind(image,core)
    entry=symbols['open_frame']
    address,body=image.symbol(entry)
    terms=Terms()
    outputs=[num(0,64)]*3
    coverage,checks=boolean(False),boolean(True)
    traces,visited={},set()
    for sample in cases('open_frame'):
        run=Reader(image,ids,terms,'open_frame',sample)
        guard,claims,_=run.result(entry)
        visited.update(run.seen)
        stores=tuple(run.result_bytes[i].term for i in range(24))
        if guard in traces:
            require(traces[guard]==(claims,stores),'ambiguous native reader branch')
            continue
        traces[guard]=claims,stores
        coverage=terms.either(coverage,guard)
        checks=terms.both(checks,terms.either(terms.no(guard),claims))
        for index in range(3):
            value=num(0,64)
            for j in range(8):
                byte=terms.resize(stores[8*index+j],64)
                value=terms.op(value,'|||',terms.op(byte,'<<<',num(8*j,64)))
            outputs[index]=terms.select(guard,value,outputs[index])
    require(visited=={(entry,i) for i in range(len(body)//4)},'open_frame misses release instructions')
    checked=terms.both(coverage,checks)
    live={v.name for v in [checked,*outputs]}
    lets=[]
    for v,expr in reversed(terms.lines):
        if v.name in live:
            live.update(re.findall(r'\b\w+\b',expr))
            lets.append(f'  let {v.name} : {typename(v.width)} := {expr}')
    names='result input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC'
    require(set(terms.vars)&live <= set(names.split()),'unbound native reader input: '+str((set(terms.vars)&live)-set(names.split())))
    packed=' ++ '.join(v.name for v in outputs)
    src=f'''import FrameSuccessLink
import Std.Tactic.BVDecide
namespace Norito.Release.FrameOpen
open Norito.Release.FramePrimitives Norito.Release.HeaderContract
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def observed ({names} : Word) : Bool × BitVec 192 :=
{chr(10).join(reversed(lets))}
  ({checked.name},{packed})
def validABI (input schema capacity schemaLen tag layout pad : Word) : Bool :=
  decide (input ≤ (18446744073709551615 : Word)-capacity ∧ schema ≤ (18446744073709551615 : Word)-schemaLen ∧
    tag ≤ 1 ∧ layout ≤ 2 ∧ pad ≤ 1 ∧ (capacity=0 ∨ input≠0))
def accept (cap used align tag layout size check pad crc : Word) : Bool :=
  let s := offsetValue (layout.setWidth 32) align
  decide (40 ≤ used ∧ used ≤ cap ∧ tag = 1 ∧ 40 ≤ s ∧ s ≤ used ∧ used-s = size ∧
    (s = 40 ∨ pad = 1) ∧ check = (if used=s then 0 else crc))
def reply (s l : Word) : BitVec 192 := (1 : Word) ++ s ++ l
theorem linked ({names} : Word) (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    let o := observed {names}
    o.1 && (o.2 == (if accept capacity used align tag layout size checksum allPaddingZero actualCRC then
      reply (offsetValue (layout.setWidth 32) align) layout else 0)) = true := by
  unfold validABI at abi
  unfold observed accept reply offsetValue
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 480}})
end Norito.Release.FrameOpen
namespace FrameOpenAudit
'''+(HERE.parent/'core_axioms.lean.inc').read_text()+'''
run_cmd checkCoreAxioms `Norito.Release.FrameOpen.linked true
end FrameOpenAudit
'''
    return re.sub(r'\bWord\b','BitVec 64',src),dict(address=address,instructions=len(body)//4,paths=len(traces))


def checksum_calls(image,core):
    """Read the actual read-only CRC BL on each path, including the empty bypass."""
    symbols,ids=bind(image,core)
    terms=Terms()
    routes=boolean(False)
    class Calls(Reader):
        invoked=False

        def call(self,target):
            if target==self.ids['crc']:
                require(not self.invoked,'unexpected repeated open_frame CRC')
                self.invoked=True
            super().call(target)
    for sample in cases('open_frame'):
        trace=Calls(image,ids,terms,'open_frame',sample)
        guard,_,_=trace.result(symbols['open_frame'])
        if trace.invoked:
            routes=terms.either(routes,guard)
    need={routes.name}
    lets=[]
    for v,expr in reversed(terms.lines):
        if v.name in need:
            need.update(re.findall(r'\b\w+\b',expr))
            lets.append(f'  let {v.name} : {typename(v.width)} := {expr}')
    names='input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC'
    require(set(terms.vars)&need <= set(names.split()),'unbound open_frame call condition')
    return f'''import FrameOpenObserved
import Std.Tactic.BVDecide
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace Norito.Release.FrameOpen
open Norito.Release.FramePrimitives
def called ({names} : BitVec 64) : Bool :=
{chr(10).join(reversed(lets))}
  {routes.name}
def needs (capacity used align tag layout size allPaddingZero : BitVec 64) :=
  let s := offsetValue (layout.setWidth 32) align
  decide (40 ≤ used ∧ used ≤ capacity ∧ tag=1 ∧ 40 ≤ s ∧ s < used ∧ used-s=size ∧ (s=40 ∨ allPaddingZero=1))
theorem calls ({names} : BitVec 64) (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    called {names} = needs capacity used align tag layout size allPaddingZero := by
  unfold validABI at abi;unfold called needs offsetValue
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 480}})
end Norito.Release.FrameOpen
namespace FrameOpenCallAudit
'''+(HERE.parent/'core_axioms.lean.inc').read_text()+'''
run_cmd checkCoreAxioms `Norito.Release.FrameOpen.calls true
end FrameOpenCallAudit
'''


def crc_mutations(image,core):
    import struct
    from frame_read import Sample,mutation_controls
    symbols,ids=bind(image,core)
    entry=symbols['open_frame'];base,code=image.symbol(entry)
    compare=0xeb0002bf # CMP X21,X0
    positions=[i for i,(w,) in enumerate(struct.iter_unpack('<I',code)) if w==compare]
    require(len(positions)==2,'unexpected positive or zero CRC comparison')
    checked={}
    for label,pos,sample in zip(('positive','empty'),positions,(Sample(actual=4322),Sample(used=40,size=0))):
        changed=bytearray(code)
        struct.pack_into('<I',changed,4*pos,compare|(21<<16)) # CMP X21,X21
        class WrongCrc:
            def symbol(self,name):
                require(name==entry,'unexpected mutation symbol')
                return base,changed
        try:
            Reader(WrongCrc(),ids,Terms(),'open_frame',sample).result(entry)
        except ValueError as error:
            require('witness disagrees' in str(error),'CRC mutation rejected outside result comparison')
            checked[label]=base+4*pos
        else:
            raise ValueError('unconditional CRC acceptance survived')
    return {'crc_comparisons':checked,'header_padding_and_output':mutation_controls(image,entry,ids,'open_frame')}


def run(frame,out,caller=None):
    from norito import sha,write_json
    from release.acyclic_progress import compile_module
    from release.header_contract import inputs,postcondition
    from release.header_writer import PIN
    from release.frame_success_crc import unite_audits
    import shutil

    frame,out=(p.resolve() for p in (frame,out))
    if caller is None:
        caller=json.loads((frame/'frame-contracts.json').read_bytes())
        if 'proof_directory' in caller:
            name=caller['proof_directory']
            require(Path(name).name==name and name.startswith('proofs-'),'invalid frame archive directory')
            frame=frame/name
    binary,core,_,ids=inputs(*(frame/'inputs'/key for key in ('image','core','artifact','ofuda','definitions')))
    linked=frame/'native-frame';crc=frame/'native/crc-copy'
    writerReceipt=(linked/'frame-success-crc.json').read_bytes()
    writers=json.loads(writerReceipt)
    require(all(caller[key]==writers[key]==ids[key] for key in ('image_sha256','core','ofuda')) and
            caller['receipts']['native_frame']==sha(writerReceipt),'open_frame dependency is from another release')
    for name in ('FrameSuccessCrc','FrameOpenChecksum'):
        require(sha((linked/(name+'.olean')).read_bytes())==writers['module_sha256'][name],
                'changed checked CRC caller module')
    out.mkdir(parents=True,exist_ok=True)
    unite_audits(frame,crc,out)
    shutil.copyfile(PIN/'.lake/build/lib/lean/audit/Norito/FramePadding.olean',out/'audit/Norito/FramePadding.olean')
    w=frame/'writers';s=frame/'success'
    paths=[out,out/'observed',out/'calls',linked,crc,crc/'machine',crc.parent/'direct-qualified',s,
           *(s/n for n in ('write_frame-actions','seal_frame-actions','seal_frame-domain','write_frame-domain')),
           frame/'word',frame/'word/native',w,*(w/n for n in ('Plain','Padded','word','bits','seal_frame','write_frame',
           'physical/Plain','physical/Padded')),frame/'header',frame/'header/header',frame/'header/bounds',
           frame/'primitives',frame/'primitives/offset',frame/'primitives/crc',PIN/'.lake/build/lib/lean']
    code,inventory=native(binary,core)
    modules={'FrameOpenObserved':sat_module(out/'observed','FrameOpenObserved',code,paths)}
    modules['FrameOpenCalls']=sat_module(out/'calls','FrameOpenCalls',checksum_calls(binary,core),paths)
    fn=next(f for f in core['fns'] if f['name']=={'module':'frame','name':'open_frame'})
    post=postcondition(core,fn,'openPost')
    for name,kind in [('FrameOpenSource','source'),('FrameOpenLink','link'),('FrameOpenMemory','memory')]:
        text=(HERE/f'frame_open_{kind}.lean.inc').read_text().replace('SIGNED_POST',post)
        modules[name]={'source':compile_module(out,name,text,paths)}
    receipt=dict(image_sha256=ids['image_sha256'],core=ids['core'],ofuda=ids['ofuda'],
                 open_post_sha256=sha(post.encode()),signed_headers_sha256=caller['receipts']['headers'],
                 crc_caller_sha256=sha(writerReceipt),native=inventory,modules=modules,
                 mutations=crc_mutations(binary,core),entry='frame::open_frame',
                 theorem='Norito.Release.FrameOpen.physical',
                 domain='Valid Darwin slices and disjoint indirect result storage, with private stack and a normally returning physical read-only CRC run on the positive path.',
                 result='All 24 result bytes encode the unique signed Option. The theorem covers malformed headers, padding, size and checksum refusals, zero payload and positive payload, and preserves caller memory outside the return slot.')
    write_json(out/'open-frame-source.json',receipt)
    return receipt


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frame',type=Path,help='signed frame-contracts release containing the native CRC caller proof')
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    print(run(args.frame,args.out)['theorem'])
