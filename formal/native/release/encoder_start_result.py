"""Prove the signed encoder::start Writer and compose it with the verified owned Text write."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest,sha,write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source, signed_clauses
from release.header_writer import projection as render_projection, sat_module
from core_binding import check_archive, objects, stale_archive_control
from release.string_results import archived


def projection(image, core, fid, entry):
    from core_arm import run as machine
    from core_expr import Terms
    from core_memory import StructReturn
    from core_source import inputs

    class CompleteSlot(StructReturn):
        def slot(self, terms, registers):
            return self.join(terms, list(reversed(registers[-2])))

    pc, code = entry
    terms = Terms()
    function = core["fns"][fid]
    _, registers, domain = inputs(core, function, terms)
    result = CompleteSlot(core, function["ret"])
    result.start(terms, registers)
    visited = set()
    paths, refused = machine(code, registers, terms, domain, 320, False, pc, image, result,
                             record_return=lambda _, counts: visited.update(counts))
    require(paths and not refused, "partial encoder initializer")
    return render_projection("encoder", terms, [terms.outcomes(paths, 320)], layout=result.fields,
                             size=result.size, visited=sorted(visited), words=len(code)//4)


def offset_source():
    # Reuse the frame proof of sf_offset over all 64-bit inputs. This initializer inlines that computation.
    source=(HERE/'frame_primitives.lean.inc').read_text()
    equation=source[source.index('def offsetValue '):source.index('-- Keep concrete bitvector')]
    proof=source[source.index('def layout '):source.index('theorem linkedPayloadStart')]
    return ('import MakotoPkg.Defs\nnamespace Norito.Release.StartOffset\nopen MakotoPkg.m_frame MakotoPkg.m_payload\n'+
            equation+proof.replace('private theorem offsetSource','theorem offsetSource')+'end Norito.Release.StartOffset\n')


def prepared_arguments(program):
    f,=(x for x in program['fns'] if x['name']=={'module':'main','name':'encode_prepared'})
    require(f['public'] and [a['mode'] for a in f['params']]==['RefMut','Ref','Ref','Value'],'wrong prepared ABI')
    out,schema,text,alignment=(a['local'] for a in f['params'])
    body=[s['kind'] for s in f['body']]
    select,start,move,write,seal=body[:5]
    variant=select['Let']['rv']['Variant']
    enum=program['types'][variant['ty']]['Enum']
    require(enum['name']=={'module':'payload','name':'Layout'} and enum['variants']==['Fixed','Compact','Dense'],
            'unknown layout encoding')
    layout=enum['variants'][variant['index']]
    require(layout=='Compact','unexpected prepared layout')
    def call(stmt,name,args):
        record=stmt['Call']
        require(program['fns'][record['callee']['Fn']]['name']=={'module':'encoder','name':name} and
                record['args']==args and not record['ghost_args'], 'wrong prepared arguments for '+name)
        return record['dst']
    def copy(i):return {'Value':{'Copy':i}}
    def ref(i,mode):return {mode:{'local':i,'proj':[]}}
    initial=call(start,'start',[copy(select['Let']['dst']),copy(alignment)])
    require(initial is not None and move['Let']['rv']=={'Use':{'Move':initial}}, 'different initialized Writer')
    state=move['Let']['dst']
    require(call(write,'write_text',[ref(state,'Mut'),ref(out,'Mut'),ref(text,'Shared')]) is None,
            'unexpected write_text result')
    # Also bind the next call's operands so the composed result is the Writer subsequently passed to seal.
    call(seal,'seal',[ref(state,'Shared'),ref(out,'Mut'),ref(schema,'Shared')])
    return layout


def controls(image,core,fid,entry):
    pc,code=entry
    # Exactly one concrete input suffices to refute an all-input claim.
    witnesses=[(4,0x5280060d,0x528005ed,0,16,'aligned offset'),
               (14,0x79003d1f,0x79003d01,1,8,'last two padding bytes'),
               (15,0xb801a11f,0xb801a101,1,8,'first four flag-padding bytes'),
               (18,0xa9000509,0xa9000109,2,16,'alignment pair source register'),
               (21,0xf900090a,0xf9000901,0,3,'returned cursor'),
               (22,0x39006109,0x3900611f,0,0,'failure flag'),
               (23,0x3900651f,0x39006509,0,0,'compact-length flag'),
               (24,0x92800009,0x92800029,1,8,'open-field sentinel')]
    source=['import StartBits','namespace Norito.Release.StartControls','open StartOffset StartBits']
    controls=[]
    for i,(index,old,new,layout,alignment,label) in enumerate(witnesses):
        off=4*index
        require(struct.unpack_from('<I',code,off)==(old,), 'stale encoder initializer mutation '+label)
        altered=bytearray(code)
        struct.pack_into('<I',altered,off,new)
        model=projection(image,core,fid,(pc,bytes(altered)))
        source.append(model.replace('def native (',f'def changed{i} ('))
        source.append(f'theorem mismatch{i} : (changed{i} {layout} {alignment}).2 ≠ '
                      f'(native {layout} {alignment}).2 := by decide +kernel')
        controls.append(dict(entry_pc=pc+off,property=label,old=old,new=new,
                             theorem='StartControls.mismatch'+str(i),layout=layout,alignment=alignment))
    source.append('end Norito.Release.StartControls')
    return '\n'.join(source)+'\n',controls


def run(public_file,text_file,benchmark_file,stage,benchmark_core=None):
    public,base=archived(public_file)
    owned,writer=archived(text_file)
    inp=base/'inputs'
    image=Image(inp/'image')
    raw=(inp/'core').read_bytes()
    core=json.loads(raw)
    ofuda=(inp/'ofuda').read_bytes()
    source=bind_source(image,raw,(inp/'artifact').read_bytes(),ofuda,(inp/'source-replay.jsonl').read_bytes())
    require(public['signed']==owned['source']==source and public['image_sha256']==owned['image_sha256']==sha(image.data)
            and owned['public_receipt_sha256']==sha(public_file.read_bytes()),'different signed prerequisites')
    defs=(inp/'definitions').read_bytes()
    require(digest('definitions',defs)==json.loads(ofuda)['definitions'] and
            defs==(base/'block/MakotoPkg/Defs.lean').read_bytes(),'different signed package declarations')
    require(owned['encoder']['theorem']=='Norito.Release.EncoderText.verified' and
            sha((writer/'EncoderText.lean').read_bytes())==owned['encoder']['proof_sha256'] and
            sha((writer/'TextWriter.lean').read_bytes())==owned['proof_sha256'], 'different owned Text result proof')
    entries=image.core_entries(core)
    fid,=(i for i,f in enumerate(core['fns']) if f['name']=={'module':'encoder','name':'start'})
    tid,=(i for i,f in enumerate(core['fns']) if f['name']=={'module':'encoder','name':'write_text'})
    pc,code=entries[fid]
    require(owned['encoder']['start']==entries[tid][0] and owned['encoder']['machine_sha256']==sha(entries[tid][1]),
            'different linked encoder::write_text body')
    bench=json.loads(benchmark_file.read_bytes())
    corepath=benchmark_core if benchmark_core is not None else benchmark_file.parent/'benchmark.core.json'
    program=corepath.read_bytes().removesuffix(b'\n')
    require(bench['benchmark_program']['benchmark_core']==digest('core',program) and
            bench['benchmark_program']['library_core']==source['core'], 'different prepared program or library Core')
    program=json.loads(program)
    chosen=prepared_arguments(program)
    # A different Text argument must invalidate the public benchmark composition.
    altered=deepcopy(program)
    entry,=(x for x in altered['fns'] if x['name']=={'module':'main','name':'encode_prepared'})
    entry['body'][3]['kind']['Call']['args'][2]={'Shared':{'local':entry['params'][1]['local'],'proj':[]}}
    try:
        prepared_arguments(altered)
    except ValueError:
        pass
    else:
        raise ValueError('accepted different prepared Text operand')
    paths=[stage,stage/'bits',writer,writer/'span',base,base/'full-word',PIN/'.lake/build/lib/lean',
           base/'block',base/'block/words']
    check_archive(public,base,[base,base/'full-word',PIN/'.lake/build/lib/lean',base/'block',base/'block/words'])
    check_archive(owned,writer,paths)
    modules={}
    def compile(name,text):
        modules[name]=compile_module(stage,name,text,paths)
    compile('StartOffset',offset_source())
    bits=(HERE/'encoder_start_bits.lean.inc').read_text().replace('PROJECT',projection(image,core,fid,(pc,code)))
    equations=sat_module(stage/'bits','StartBits',bits,paths)
    compile('EncoderStart',(HERE/'encoder_start.lean.inc').read_text().replace('SIGNED_START',signed_clauses(core, 'start', fid)))
    examples,mutations=controls(image,core,fid,(pc,code))
    compile('StartControls',examples)
    changed=dict(core,fns=list(core['fns']))
    fn=changed['fns'][fid]=deepcopy(core['fns'][fid])
    bound=fn['ensures'][3]['prop']['kind']['Binary'][2]['kind']['Binary'][2]['kind']
    require(bound=={'Int':'40'},'different minimum frame offset')
    bound['Int']='41'
    compile('StartSourceControl','import EncoderStart\nnamespace Norito.Release.StartSourceControl\n'
        'open MakotoPkg.m_payload MakotoPkg.m_encoder\n'+signed_clauses(changed, 'start', fid)+'''
theorem changedMinimum : ¬signed .v_Compact 8 (EncoderStart.initialized .v_Compact 1 8) := by
  intro claim
  have range := claim.2.2.2.1
  change (40 : Int)=0 ∨ (40 : Int)≥41 at range
  omega
end Norito.Release.StartSourceControl
''')
    compile('PreparedStart','import EncoderStart\nnamespace Norito.Release.PreparedStart\nopen SpanHeap\n'+f'''
/-- The benchmark Core forwards the initialized Compact writer, output loan and prevalidated Text object. -/
theorem writeText (heap : Heap) (dst cap src alignment : W)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+65544<2^64)
    (separate : src.toNat+65544≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let first := EncoderStart.initialized .v_{chosen} 1 alignment
    let pos := EncoderStart.cursor 1 alignment
    let r := TextWriter.machine heap dst cap pos src (TextWriter.usedWord heap src) .v_{chosen}
    let bits := EncoderText.row first r.ok
    let result := if EncoderText.called bits then r.after else heap
    StartBits.native 1 alignment = (true,EncoderStart.record first) ∧
    EncoderStart.signed .v_{chosen} alignment.toNat first ∧
    EncoderText.signed first (EncoderText.writer first bits r.next.toNat) (view heap dst cap) (view result dst cap) ∧
    (pos=0 → result=heap) ∧
    (pos≠0 → result=r.after ∧ TextWriter.signedPost (view heap dst cap) (view result dst cap)
      pos.toNat r.next.toNat .v_{chosen} (TextWriter.value heap src) r.ok) := by
  obtain ⟨bytes,start,wrote,_,skipped,called⟩ := EncoderStart.writeText heap dst cap src .v_{chosen} 1 alignment rfl mapped separate
  exact ⟨bytes,start,wrote,skipped,called⟩
#print axioms writeText
end Norito.Release.PreparedStart
''')
    return dict(proof_directory=stage.name,image_sha256=sha(image.data),signed=source,entry='encoder::start',
                entry_address=pc,entry_words=len(code)//4,returned_bytes=40,machine_sha256=sha(code),
                compiled_modules=objects(stage,paths),stale_module_control=stale_archive_control(stage,paths),
                signed_obligations=len(core['fns'][fid]['ensures']),modules=modules,native_equations=equations,
                native_mutations=mutations,changed_source_clause='minimum frame offset',benchmark_operand_control=True,
                benchmark_core=bench['benchmark_program']['benchmark_core'],prepared_layout=chosen,
                benchmark_receipt_sha256=sha(benchmark_file.read_bytes()),encoder_text_receipt_sha256=sha(text_file.read_bytes()),
                theorems=['EncoderStart.start','EncoderStart.writeText','PreparedStart.writeText'],
                scope='Linked Darwin ARM64 library, all layouts and 64-bit alignments, mapped disjoint Writer, output and Text loans with a returning memcpy. The two-call composition ends at the Writer passed to seal.')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('public','text','benchmark','out'):
        cli.add_argument(name,type=Path)
    cli.add_argument('--benchmark-core',type=Path,help='benchmark Core when stored separately from its receipt')
    args=cli.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    result=run(args.public,args.text,args.benchmark,stage,args.benchmark_core)
    write_json(stage/'encoder-start.json',result)
    write_json(args.out/'encoder-start.json',result)
    print(result['entry'],result['entry_words'],result['returned_bytes'],len(result['native_mutations']))
