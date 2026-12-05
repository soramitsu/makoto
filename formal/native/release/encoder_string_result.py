"""Qualify the linked encoder::write_string, including the inlined payload validation and span write."""
import argparse
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from collection_calls import Ptr, value_of
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.encoder_text_rows import source_length
from release.module_identity import check_archive, objects, stale_archive_control
from release.string_results import archived
from span_calls import Caller
from utf8 import Routine, VerificationError


class Writer(Caller):
    def __init__(self,*args):
        super().__init__(*args)
        # Truncate the shared tagged-encoder harness to this three-argument ABI.
        for reg in (3,4,8):
            self.x.pop(reg,None)

    def store(self,p,bs):
        require(p.area in ('state','stack'),'unexpected native writer store')
        super().store(p,bs)


def rows(entry,targets):
    routine=Routine(*entry)
    observed=[]
    for layout,failed,marked,valid,put in product(range(3),range(2),range(2),range(2),range(2)):
        state=Writer('encoder','write_string',layout,0,0,0,put,valid,failed,marked)
        state.exec(routine,targets)
        state.verify()
        final=state.read(Ptr('state'),40)
        pos=value_of(final[16:24])
        require(pos in ('pos','final'),'incorrect writer cursor')
        observed.append(int(pos=='final')+2*final[24]+4*final[25]+8*int('utf' in state.events)+16*int('span' in state.events)+32*state.x[0])
    require(routine.seen==set(range(0,len(entry[1]),4)),'unvisited encoder string word')
    return observed


def mutations(entry,targets,expected):
    start,body=entry
    tests=[(0,1<<10,'failed flag field'),(4,1<<24,'sticky failure branch'),
           (0x30,1<<5,'output slice descriptor'),(0x34,1<<5,'input slice descriptor'),
           (0x3c,1<<10,'validator span end'),(0x44,1<<5,'validator span start'),(0x48,1,'validator target'),
           (0x4c,1<<19,'validator result bit'),(0x54,1<<12,'prefix mode'),
           (0x58,1<<10,'span destination'),(0x60,1<<16,'span cursor'),(0x64,1,'span target'),
           (0x6c,1,'span success branch'),(0x70,1<<10,'success cursor offset'),(0x88,1<<10,'failure flag offset'),
           (0xac,1<<12,'compact layout comparison'),(0xb0,1<<10,'compact flag offset'),
           (8,1<<5,'sticky unit return'),(0x9c,1<<5,'failure unit return'),(0xc4,1<<5,'success unit return')]
    controls=[]
    for off,mask,label in tests:
        changed=bytearray(body)
        word,=struct.unpack_from('<I',changed,off)
        struct.pack_into('<I',changed,off,word^mask)
        try:
            found=rows((start,changed),targets)
        except (ValueError, VerificationError, KeyError, TypeError, AttributeError):
            pass
        else:
            require(found!=expected,'accepted encoder string mutation '+label)
        controls.append(dict(pc=start+off,property=label,old=word,new=word^mask))
    return controls



def source_body(core,ids):
    fid=ids['encoder','write_string']
    fields,=([field['name'] for field in t['Struct']['fields']] for t in core['types']
             if t.get('Struct',{}).get('name')=={'module':'encoder','name':'Writer'})
    guard,early,cursor,layout,write,result,advance,done=[s['kind'] for s in core['fns'][fid]['body']]

    def loaded(stmt,field):
        let=stmt['Let']
        require(let['rv']=={'Load':{'local':0,'proj':[{'Field':fields.index(field)}]}},
                'changed encoder source writer field '+field)
        return let['dst']

    failed=loaded(guard,'failed')
    args=early['If']
    early_return,=args['then_block']
    require(args['cond']=={'Copy':failed} and args['else_block']==[] and
            early_return['kind']==done=={'Return':{'value':None}},'different sticky failure path')
    call=write['Call']
    require(call['callee']=={'Fn':ids['payload','write_string']} and not call['ghost_args'] and
            call['args']==[{'Mut':{'local':1,'proj':[]}}, {'Value':{'Copy':loaded(cursor,'pos')}},
                           {'Value':{'Copy':loaded(layout,'layout')}}, {'Shared':{'local':2,'proj':[]}}],
            'different source payload call operands')
    let=result['Let']
    require(let['rv']=={'Use':{'Copy':call['dst']}},'incorrect source payload result')
    finish=advance['Call']
    require(finish['callee']=={'Fn':ids['encoder','advance']} and finish['dst'] is None and not finish['ghost_args'] and
            finish['args']==[{'Mut':{'local':0,'proj':[]}}, {'Value':{'Copy':let['dst']}},
                             {'Value':{'Const':{'Bool':True}}}],'incorrect source state advancement')


def run(public_file,span_file,string_file,stage):
    files=[public_file,span_file,string_file]
    inputs=[archived(path) for path in files]
    hashes=[]
    for path,(obj,directory) in zip(files,inputs,strict=True):
        data=(directory/path.name).read_bytes()
        require(json.loads(data)==obj and path.read_bytes()==data,'changed input receipt')
        hashes.append(sha(data))
    (public,archive),(span,writer),(strings,reader)=inputs
    inp=archive/'inputs'
    raw=(inp/'core').read_bytes()
    image=Image(inp/'image')
    certificate=(inp/'ofuda').read_bytes()
    source=bind_source(image,raw,(inp/'artifact').read_bytes(),certificate,(inp/'source-replay.jsonl').read_bytes())
    definitions=(inp/'definitions').read_bytes()
    require(digest('definitions',definitions)==json.loads(certificate)['definitions'] and
            definitions==(archive/'block/MakotoPkg/Defs.lean').read_bytes(),'different source definitions')
    require(all(report['signed']==source and report['image_sha256']==sha(image.data) for report,_ in inputs) and
            strings['validator_receipt_sha256']==span['byte_model_receipt_sha256']==hashes[0] and
            strings['span_writer_receipt_sha256']==hashes[1], 'mismatched encoder string dependencies')
    core=json.loads(raw)
    ids={(f['name']['module'],f['name']['name']):i for i,f in enumerate(core['fns'])}
    source_body(core,ids)
    entries=image.core_entries(core)
    fid=ids['encoder','write_string']
    entry=entries[fid]
    utf=entries[ids['simdutf8','valid_utf8']]
    put=entries[ids['payload','put_span']]
    payload=entries[ids['payload','write_string']]
    require(public['theorem']=='Norito.Release.Utf8Complete.validator' and
            span['theorem']=='Norito.Release.SpanWriter.verified' and
            'StringResults.writeString' in strings['source_theorems']['payload::write_string'] and
            put[0]==span['start'] and sha(put[1])==span['machine_sha256'] and
            payload[0]==strings['entries']['write_string']['address'] and
            sha(payload[1])==strings['entries']['write_string']['machine_sha256'],'incorrect optimized string callee')
    targets={'utf':utf[0],'put':put[0],'get':None}
    machine=rows(entry,targets)
    controls=mutations(entry,targets,machine)
    paths=[stage,reader,reader/'fixed',writer,archive,archive/'full-word',PIN/'.lake/build/lib/lean',
           archive/'block',archive/'block/words']
    for report,directory in inputs:
        check_archive(report,directory,paths)
    length=source_length(core,fid)
    text=(HERE/'encoder_string_result.lean.inc').read_text().replace('MACHINE_ROWS',str(machine)).replace('SOURCE_LENGTH',length)
    theorem=compile_module(stage,'EncoderString',text,paths)
    changed=dict(core,fns=list(core['fns']))
    fn=changed['fns'][fid]=deepcopy(core['fns'][fid])
    label=fn['ensures'][0]['prop']['kind']['Call'][1][-1]['kind']
    label['Bool']=not label['Bool']
    changed_length=source_length(changed,fid)
    control_source='''import EncoderString
namespace Norito.Release.EncoderStringControl
open MakotoPkg.m_encoder MakotoPkg.m_payload
def before : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩
def after : T_Writer := {before with f_pos:=1, f_compact_length:=true}
theorem rejected : EncoderString.signed before after [0] [0] ∧ ¬sf_write_state before after [0] [0] CHANGED := by
  simp [EncoderString.signed,sf_write_state,sf_wrote,before,after,Makoto.Seq.len]
end Norito.Release.EncoderStringControl
'''.replace('CHANGED',changed_length)
    control=compile_module(stage,'EncoderStringControl',control_source,paths)
    for report,directory in inputs:
        check_archive(report,directory,paths)
    compiled=objects(stage,paths)
    stale=stale_archive_control(stage,paths)
    require([sha(f.read_bytes()) for f in files]==hashes,'receipt changed during encoder string replay')
    return dict(proof_directory=stage.name,signed=source,image_sha256=sha(image.data),compiled_modules=compiled,
                stale_module_control=stale,entry='encoder::write_string',start=entry[0],machine_sha256=sha(entry[1]),
                machine_words=len(entry[1])//4,discriminant_cases=len(machine),native_mutations=controls,
                source_mutations=['compact length marker'],proof_sha256=theorem,source_control_sha256=control,
                native_callees={'simdutf8::valid_utf8':utf[0],'payload::put_span':put[0]},
                verified_inlined_source='payload::write_string',validator_receipt_sha256=hashes[0],
                span_receipt_sha256=hashes[1],string_receipt_sha256=hashes[2],
                theorem='Norito.Release.EncoderString.verified',
                state_and_return_theorems=['Norito.Release.EncoderString.outcome','Norito.Release.EncoderString.unitReturn'],
                domain='Three typed layouts, 64-bit cursors, separate Writer and byte-slice loans, representable nonwrapping slice ends, isolated private stack, and returning Darwin memcpy.')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('public','span','strings','out'):
        cli.add_argument(name,type=Path)
    a=cli.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=a.out.resolve()))
    result=run(a.public,a.span,a.strings,stage)
    write_json(stage/'encoder-string.json',result)
    write_json(a.out/'encoder-string.json',result)
    print(result['entry'],result['machine_words'],result['discriminant_cases'],len(result['compiled_modules']))
