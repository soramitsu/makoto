"""Verify the signed Option and byte returns of the three optimized span readers."""
import argparse
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from collection_calls import Ptr, value_of
from flow import PIN
from macho import Image, require
from norito import sha, write_json
from release import string_results
from release.acyclic_progress import compile_module
from release.container_collections import ReleaseState
from release.composition_source import signed_clauses
from span_calls import bind
from utf8 import Routine, VerificationError

NAMES=('get_span','read_field','read_bytes')


class Reader(ReleaseState):
    def range(self,p,n):
        if isinstance(p,Ptr) and p.area=='stack':
            require(p.off>=-64,'stack access beyond the reader frame')
        super().range(p,n)

    def callee(self):
        require(self.frame==64,'incorrect stack depth at prefix call')
        self.mode = self.x[3]
        super().callee()

    def store(self,p,data):
        require(p.area in ('stack','out'),'unexpected reader store')
        super().store(p,data)


def observe(name,start,body,target):
    r=Routine(start,body)
    rows=[]
    for layout,private,present,relation in product(range(3),range(2),range(2),(-1,0,1)):
        s=Reader(name,layout,private,present,0,relation,0,0,0,0)
        s.exec(r,target)
        s.verify()
        data=s.read(Ptr('out'),24)
        tag,first,second=[value_of(data[i:i+8]) for i in (0,8,16)]
        require(s.count==1 and s.mode in (0,1) and tag in (0,1) and first in (0,'next') and
                second in (0,'last'),'unknown reader result bytes or mode')
        rows.append(32*int(s.mode)+4*int(tag)+8*int(first=='next')+16*int(second=='last'))
    require(len(r.seen)==len(r.words),'unchecked span reader instruction')
    return rows


def observe_entries(image,core):
    all_entries=image.core_entries(core)
    ids=bind(core)
    fid=next(i for i,f in enumerate(core['fns']) if f['name']=={'module':'payload','name':'get_span'})
    target=all_entries[ids['payload','get_prefix']][0]
    entries,rows,rejected={},[],[]
    for name in NAMES:
        idx=next(i for i,f in enumerate(core['fns']) if f['name']=={'module':'payload','name':name})
        addr,body=all_entries[idx]
        reference=observe(name,addr,body,target)
        rows.extend(reference)
        checks=[(0x1c,1,'prefix call'),(0x30,1<<16,'remaining bytes comparison'),(0x34,1,'fitting span branch'),
                (0x80,1<<10,'result fields')] if idx==fid else [
                (0x18,1<<10,'layout constant'),(0x1c,1<<12,'layout condition'),(0x24,1,'prefix call'),
                (0x40,1<<16,'remaining bytes comparison'),(0x50,1<<12,'selected field start'),
                (0x6c,1<<10,'result fields')]
        for pc,mask,reason in checks:
            candidate=bytearray(body)
            word,=struct.unpack_from('<I',candidate,pc)
            struct.pack_into('<I',candidate,pc,word^mask)
            try:
                actual=observe(name,addr,candidate,target)
            except (ValueError,VerificationError,KeyError,TypeError,AttributeError):
                pass
            else:
                require(actual!=reference,'accepted '+name+' '+reason+' mutation')
            rejected.append(name+' '+reason)
        entries[name]=dict(start=addr,words=len(body)//4,machine_sha256=sha(body))
    return entries,rows,rejected


def signed_controls(core,render):
    mutated=dict(core,fns=list(core['fns']))
    for name in NAMES:
        i=next(i for i,f in enumerate(core['fns']) if f['name']=={'module':'payload','name':name})
        fn=mutated['fns'][i]=deepcopy(core['fns'][i])
        arms=fn['ensures'][0]['prop']['kind']['Match'][1]
        require(arms[1]['pattern']=='None' and set(arms[1]['body']['kind'])=={'Not'},
                'different signed reader rejection')
        arms[1]['body']=arms[1]['body']['kind']['Not']
    source=render(mutated, 'spans').replace('SpanReadSigned','SpanReadMutant')
    source=source.replace('import Utf8Pack','import SpanRead')
    return source+'''
namespace Norito.Release.SpanReadControls
open MakotoPkg.m_payload

theorem emptyInput : ∀ mode, SpanRead.getSpan [] 0 1 mode=none := by
  intro mode
  simp [SpanRead.getSpan,PrefixResult.getPrefix]

theorem rejected :
    ¬SpanReadMutant.spanPost [] 0 1 0 0 false false ∧
    ¬SpanReadMutant.fieldPost [] 0 1 0 0 1 false ∧
    ¬SpanReadMutant.bytesPost [] 0 1 0 0 1 false := by
  simp [SpanReadMutant.spanPost,SpanReadMutant.fieldPost,SpanReadMutant.bytesPost,sf_has_prefix,Makoto.Seq.len]

end Norito.Release.SpanReadControls
'''


def run(public_file,span_file,stage):
    from release.module_identity import objects
    _,utf=string_results.archived(public_file)
    _,writer=string_results.archived(span_file)
    nested=stage/'strings'
    nested.mkdir()
    dependency=string_results.run(public_file,span_file,nested)
    flow=dependency['prefix_control_flow']
    require(flow['reachable_words']+len(flow['unreachable_word_offsets'])==dependency['entries']['get_prefix']['function_words'],
            'missing complete prefix flow proof')
    write_json(nested/'string-results.json',dependency)
    image=Image(utf/'inputs/image')
    core=json.loads((utf/'inputs/core').read_bytes())
    require(dependency['image_sha256']==sha(image.data),'different prefix image')
    entries,rows,controls=observe_entries(image,core)
    paths=[stage,nested,nested/'fixed',writer,utf,utf/'full-word',PIN/'.lake/build/lib/lean',utf/'block',utf/'block/words']
    modules={}
    modules['SpanReadSigned']=compile_module(stage,'SpanReadSigned',signed_clauses(core, 'spans'),paths)
    text=(HERE/'span_reader_result.lean.inc').read_text().replace('OBSERVED_ROWS',str(rows))
    modules['SpanRead']=compile_module(stage,'SpanRead',text,paths)
    modules['SpanReadControls']=compile_module(stage,'SpanReadControls',signed_controls(core,signed_clauses),paths)
    compiled=objects(stage,paths)
    return dict(compiled_modules=compiled, signed=dependency['signed'],image_sha256=sha(image.data),prefix_receipt_sha256=sha((nested/'string-results.json').read_bytes()),
                theorem='Norito.Release.SpanRead.verified',entries=entries,proof_directory=stage.name,
                modules=modules,native_mutations=controls,signed_mutations=[name+' None polarity' for name in NAMES],
                domain='Typed layout or private Boolean mode, 64-bit cursors, mapped nonwrapping disjoint input, output and private stack.')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path)
    cli.add_argument('span',type=Path)
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    receipt=run(args.public,args.span,stage)
    write_json(stage/'span-readers.json',receipt)
    write_json(args.out/'span-readers.json',receipt)
    print('Verified signed get_span, read_field and read_bytes')
