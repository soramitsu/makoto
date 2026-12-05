"""Join the order of the public frame writes to one mutable caller buffer."""
from pathlib import Path
from release import header_writer


def parts_source():
    keys=[0,1,2,3,4,5,22,39]
    statements=[f'have k{i} := gets {i} (by omega) (by omega) (by omega)' for i in keys]
    return (Path(__file__).parent/'frame_success.lean.inc').read_text().replace('FIELD_GETS','\n  '.join(statements)).replace('FIELD_LIST',','.join('k'+str(i) for i in keys))


def actions(image,core,mode):
    from frame_write import bind,PathProof,Sample
    from core_expr import Terms,boolean,num,typename
    from macho import require
    import re
    entries,targets=bind(image,core)
    t=Terms()
    candidates=[Sample(),Sample(length=40),Sample(length=0),Sample(length=120),Sample(cap=20),
                Sample(length=125829120,cap=134217728,src=134217728),Sample(schema=9),Sample(src=3),
                Sample(length=80,src=100),Sample(align=3),Sample(align=3,length=100000000)]
    # Codes are ordered lists of actual call instructions. Each argument and the
    # heads/tails of those lists are already obligations of the path predicate.
    program={():0,('header','word'):1,('crc','header','word'):2,('header','crc','word'):3}
    complete=boolean(False);claims=boolean(True);ret=num(0,2)
    for candidate in candidates:
        st=PathProof(image,targets,t,mode,candidate)
        guard,good=st.result(entries[mode])
        code=program[tuple(st.events)];complete=t.either(complete,guard);claims=t.both(claims,t.either(t.no(guard),good))
        ret=t.select(guard,num(code,2),ret)
    def expression(result):
        live={result.name};body=[]
        for field,value in reversed(t.lines):
            if field.name in live:
                live.update(re.findall(r'\b\w+\b',value))
                body.append(f'  let {field.name} : {typename(field.width)} := {value}')
        require(set(t.vars)&live <= set('out schema src cap schemaLen srcLen n align layout'.split()),'unexpected frame action dependency')
        return '\n'.join([*reversed(body),'  '+result.name])
    mod='FrameSealActions' if mode=='seal_frame' else 'FrameCopyActions'
    child='SealWriterRefusal' if mode=='seal_frame' else 'CopyWriterRefusal'
    domain='out schema cap schemaLen layout' if mode=='seal_frame' else 'out schema src cap schemaLen srcLen layout'
    acceptance='sealOK' if mode=='seal_frame' else 'writeOK'
    length='n-offsetValue (layout.setWidth 32) align' if mode=='seal_frame' else 'n'
    val=2 if mode=='seal_frame' else 3
    pars='(out schema src cap schemaLen srcLen n align layout : BitVec 64)'
    args='out schema src cap schemaLen srcLen n align layout'
    code=f"""import {child}
import Std.Tactic.BVDecide
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace {mod}
open Norito.Release.FramePrimitives
def run {pars} : BitVec 2 :=
{expression(ret)}
def covered {pars} : Bool :=
{expression(t.both(complete,claims))}
theorem route {pars} (abi : {child}.valid {domain} = true) :
    (covered {args} && (run {args} == (if {child}.{acceptance} layout align cap schemaLen srcLen n then
      (if {length} = 0 then 1 else {val}) else 0))) = true := by
  unfold {child}.valid at abi
  unfold run covered {child}.{acceptance} offsetValue
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 300}})
end {mod}
namespace {mod}.Audit
"""+(header_writer.HERE.parent/'core_axioms.lean.inc').read_text()+f'\nrun_cmd checkCoreAxioms `{mod}.route true\nend {mod}.Audit\n'
    return mod,code


def missing_call_controls(image, core, mode):
    """Dropping any one of the three positive-path BLs must invalidate the caller proof."""
    from core_expr import Terms
    from frame_write import bind,PathProof,Sample
    from macho import require
    import struct

    entries,targets=bind(image,core)
    entry=entries[mode]
    base,code=image.symbol(entry)
    mutations={}
    for i,(word,) in enumerate(struct.iter_unpack('<I',code)):
        if word >> 26 != 0b100101:
            continue
        offset=word & 0x3ffffff
        if offset & 0x2000000:
            offset-=0x4000000
        pc=base+4*i
        target=pc+4*offset
        for callee in ('write_header','crc','write_word'):
            if target!=targets[callee]:
                continue
            require(callee not in mutations,'unexpected repeated frame call')
            patched=bytearray(code)
            struct.pack_into('<I',patched,i*4,0x14000001)
            class MissingCall:
                def symbol(self,name):
                    require(name==entry,'mutant left the public function')
                    return base,patched
            try:
                PathProof(MissingCall(),targets,Terms(),mode,Sample()).result(entry)
            except ValueError as error:
                require('unknown instruction' not in str(error),'mutation escaped the supported decoder')
                mutations[callee]=dict(pc=pc,rejection=str(error))
            else:
                raise ValueError(f'omitting {callee} from {mode} escaped the check')
    require(set(mutations)=={'write_header','crc','write_word'},'missing frame mutation site')
    return mutations


def admission(mode):
    seal=mode=='seal_frame'
    name='FrameSealAdmission' if seal else 'FrameCopyAdmission'
    writer='SealWriterRefusal' if seal else 'CopyWriterRefusal'
    guard='sealOK' if seal else 'writeOK'
    domain='out schema cap sch reg' if seal else 'out schema src cap sch sl reg'
    span='n-start' if seal else 'n'
    hargs='od sd out schema packed cap reg start size'
    src=f"""import {writer}
import HeaderSlotPlainCandidate
import HeaderSlotPaddedCandidate
import Std.Tactic.BVDecide
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace {name}
open Norito.Release.FramePrimitives
theorem header (od sd out schema src cap sch sl n a reg : BitVec 64) (packed : BitVec 128)
    (abi : {writer}.valid {domain} = true) (accepted : {writer}.{guard} reg a cap sch sl n = true) :
    let start := offsetValue (reg.setWidth 32) a
    let size := {span}
    (if start = 40 then HeaderSlotPlain.domain {hargs} else HeaderSlotPadded.domain {hargs}) = true := by
  unfold {writer}.valid at abi
  unfold {writer}.{guard} offsetValue at accepted
  dsimp only
  unfold HeaderSlotPlain.domain HeaderSlotPadded.domain offsetValue
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 180}})
end {name}
namespace {name}.Audit
"""+(header_writer.HERE.parent/'core_axioms.lean.inc').read_text()+f'\nrun_cmd checkCoreAxioms `{name}.header true\nend {name}.Audit\n'
    return name,src


def run(inputs, header, primitives, writers, word, out):
    """Replay the caller's complete Some contracts on a single mutable output view."""
    from concurrent.futures import ThreadPoolExecutor
    import json
    from macho import require
    from norito import sha,write_json
    from release.header_contract import inputs as bind_inputs
    from release.header_writer_core import signed_clauses

    inputs,header,primitives,writers,word,out=(x.resolve() for x in (inputs,header,primitives,writers,word,out))
    out.mkdir(parents=True,exist_ok=True)
    image,core,_,ids=bind_inputs(*(inputs/p for p in ('image','core','artifact','ofuda','definitions')))
    receipts={}
    for key,directory,filename in [('header',header,'header-source.json'),('word',word,'frame-word.json'),
                                  ('primitives',primitives,'frame-primitives.json'),('writer',writers,'header-writer.json')]:
        data=(directory/filename).read_bytes()
        receipt=json.loads(data)
        require(receipt['image_sha256']==ids['image_sha256'],'public success dependency uses another image')
        if key in ('word','writer'):
            require(receipt['core']==ids['core'] and receipt['ofuda']==ids['ofuda'],'public success dependency uses another release')
        receipts[key]=sha(data)
    paths=[out,word,word/'native',writers,*(writers/name for name in
           ('Plain','Padded','word','bits','seal_frame','write_frame','physical/Plain','physical/Padded')),
           header,primitives,primitives/'offset',primitives/'crc',header_writer.PIN/'.lake/build/lib/lean']
    modules={}
    def lean(name,source):
        modules[name]={'source':header_writer.compile_module(out,name,source,paths)}

    clauses=signed_clauses(core,public_some=True)
    lean('FrameSuccessParts',parts_source())
    lean('FrameSuccessClauses',(header_writer.HERE/'frame_success_clauses.lean.inc').read_text().replace('SIGNED_SOME',clauses))
    def both(mode):
        proofs=[]
        for label,(name,code) in [('actions',actions(image,core,mode)),('domain',admission(mode))]:
            directory=out/(mode+'-'+label)
            proofs.append((name,directory,header_writer.sat_module(directory,name,code,paths)))
        return proofs
    with ThreadPoolExecutor(max_workers=2) as pool:
        for group in pool.map(both,('seal_frame','write_frame')):
            for name,directory,info in group:
                paths.append(directory);modules[name]=info
    lean('FrameSuccessMemory',(header_writer.HERE/'frame_success_memory.lean.inc').read_text())
    lean('FrameSuccessLink',(header_writer.HERE/'frame_success_link.lean.inc').read_text())
    lean('FrameSuccessPhysical',(header_writer.HERE/'frame_success_physical.lean.inc').read_text())
    controls={mode:missing_call_controls(image,core,mode) for mode in ('write_frame','seal_frame')}
    result=dict(missing_call_controls=controls,image_sha256=ids['image_sha256'],core=ids['core'],ofuda=ids['ofuda'],
                definitions_sha256=ids['source_sha256'],dependencies=receipts,modules=modules,
                generated_some_clauses_sha256=sha(clauses.encode()),
                entries={'frame::seal_frame':'Norito.Release.FrameSuccess.sealSuccess',
                         'frame::write_frame':'Norito.Release.FrameSuccess.copySuccess'},
                result='Signed Some postconditions, actual returned length and tag, and the entire caller-memory view after each ordered native call.',
                crc_boundary='For a positive payload the linked CRC helper returns its CRC64-XZ and preserves caller bytes outside the requested copy. The seal call passes a null destination. The empty path executes no CRC helper.')
    write_json(out/'frame-success.json',result)
    return result
