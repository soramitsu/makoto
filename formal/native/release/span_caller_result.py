"""Replay two payload writer wrappers, their signed contracts and the linked span callee."""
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
from flow import PIN
from macho import Image, require
from norito import sha, write_json
from release import span_writer_result
from release.acyclic_progress import compile_module
from release.header_writer_core import signed_clauses
from release.normal_effects import proof_directory
from span_calls import Caller, bind
from utf8 import Routine, VerificationError


class Writer(Caller):
    def branch_link(self,address,targets):
        self.helper_mode = self.x[2]
        super().branch_link(address,targets)

    def store(self,p,data):
        require(p.area=='stack','unexpected direct store by span wrapper')
        super().store(p,data)


def observe(name,start,body,target):
    r = Routine(start,body)
    rows = []
    for layout,ok in product(range(3),range(2)):
        s = Writer('payload',name,layout,0,0,0,ok,0,0,0)
        s.exec(r,{'put':target,'utf':None,'get':None})
        s.verify()
        require(s.events==['span'] and s.helper_mode in (0,1),'missing returning span helper')
        rows.append(s.x[0] + 2*int(s.x[1]=='final') + 4*s.helper_mode)
    require(len(r.seen)==len(r.words),'unvisited instruction in '+name)
    return rows


def observe_entries(image,core):
    entries = image.core_entries(core)
    ids = bind(core)
    target, helper = entries[ids['payload','put_span']]
    functions, rows, controls = {}, [], []
    for name in ('write_field','write_bytes'):
        start,body = entries[ids['payload',name]]
        reference = observe(name,start,body,target)
        rows.extend(reference)
        for pc,mask,reason in [(0x10,1<<5,'source descriptor'),(0x18,1<<10,'layout tag'),
                               (0x1c,1<<12,'comparison sense'),(0x20,1<<10,'destination descriptor'),
                               (0x28,1,'callee address'),(0x2c,1<<10,'return address reload')]:
            mutated=bytearray(body)
            word,=struct.unpack_from('<I',body,pc)
            struct.pack_into('<I',mutated,pc,word^mask)
            try:
                wrong=observe(name,start,mutated,target)
            except (ValueError,VerificationError,KeyError,TypeError,AttributeError):
                pass
            else:
                require(wrong!=reference,'accepted '+name+' '+reason+' mutation')
            controls.append(name+' '+reason)
        functions[name]=dict(start=start,instructions=len(body)//4,machine_sha256=sha(body))
    return functions,rows,controls,target,sha(helper)


def signed_controls(core):
    mutated = dict(core,fns=list(core['fns']))
    names = ('write_field','write_bytes')
    for name,old in zip(names,(0,2),strict=True):
        fid = bind(core)['payload',name]
        fn = mutated['fns'][fid] = deepcopy(core['fns'][fid])
        none = fn['ensures'][0]['prop']['kind']['Match'][1][1]['body']
        short = none['kind']['Binary'][2]['kind']['Binary']
        size = short[1]['kind']['Binary'][2]['kind']['Call'][1]
        _,index = size[0]['kind']['Binary'][2]['kind']['Variant']
        require(index==old,'changed signed layout test')
        size[0]['kind']['Binary'][2]['kind']['Variant'][1]=1
    clauses = '\n'.join(signed_clauses(mutated,span_wrapper=name) for name in names)
    return 'import SpanCaller\nnamespace SpanCallerControl\n'+clauses+'''
theorem fieldFailure : ¬write_field [0] [0] [] 0 0 .v_Fixed false := by
  simp [write_field,MakotoPkg.m_payload.sf_field_size,MakotoPkg.m_payload.sf_groups,Makoto.Seq.len]
theorem bytesFailure : ¬write_bytes [0] [0] [] 0 0 .v_Compact false := by
  simp [write_bytes,MakotoPkg.m_payload.sf_field_size,MakotoPkg.m_payload.sf_groups,Makoto.Seq.len]
end SpanCallerControl
'''


def run(public_file,span_file,stage):
    from release.module_identity import check_archive, objects
    public=json.loads(public_file.read_bytes())
    archive=proof_directory(public_file,public)
    span=json.loads(span_file.read_bytes())
    writer=proof_directory(span_file,span)
    require(span==json.loads((writer/'span-writer.json').read_bytes()),'changed archived span receipt')
    replayed=stage/'span'
    replayed.mkdir()
    proof=span_writer_result.run(public_file,replayed)
    require({k:v for k,v in proof.items() if k!='proof_directory'} ==
            {k:v for k,v in span.items() if k!='proof_directory'},'span checker produced a different result')
    write_json(replayed/'span-writer.json',proof)
    inp=archive/'inputs'
    image=Image(inp/'image')
    core=json.loads((inp/'core').read_bytes())
    entries,rows,controls,target,body_hash=observe_entries(image,core)
    require(target==proof['start'] and body_hash==proof['machine_sha256'],'wrong span callee')
    signed='\n\n'.join(signed_clauses(core,span_wrapper=name) for name in entries)
    src=(HERE/'span_caller_result.lean.inc').read_text().replace('SIGNED',signed).replace('ROWS',str(rows))
    paths=[stage,replayed,archive,archive/'full-word',PIN/'.lake/build/lib/lean',archive/'block',archive/'block/words']
    check_archive(span,writer,[writer,*paths])
    module=compile_module(stage,'SpanCaller',src,paths)
    control=compile_module(stage,'SpanCallerControl',signed_controls(core),paths)
    compiled=objects(stage,paths)
    return dict(compiled_modules=compiled, signed=proof['signed'],image_sha256=sha(image.data),entries=entries,
                proof_directory=stage.name,span_receipt_sha256=sha(span_file.read_bytes()),
                replayed_span_directory=replayed.name,observed_rows=rows,native_mutations=controls,
                signed_mutations=['field prefix layout','byte prefix layout'],signed_control_sha256=control,
                theorem='Norito.Release.SpanCaller.verified',module_sha256=module,
                domain=proof['domain'])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path,help='verified utf8-result.json')
    cli.add_argument('span',type=Path,help='verified span-writer.json')
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    proof=run(args.public,args.span,stage)
    write_json(stage/'span-callers.json',proof)
    write_json(args.out/'span-callers.json',proof)
    print('Replayed signed write_field and write_bytes on all three layouts')
