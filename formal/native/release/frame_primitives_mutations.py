"""Show that changing either linked ARM64 primitive changes a concrete public return."""
import argparse
import json
from pathlib import Path
import struct
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, words
from macho import Image,require
from norito import sha,write_json
from release.acyclic_progress import compile_module
from release.frame_primitives import project


def run(imagefile,corefile,out):
    image=Image(imagefile); core=json.loads(corefile.read_bytes()); entries=image.core_entries(core)
    source=['import Lean','namespace Norito.Release.FramePrimitives.Mutations']; controls={}
    for name,encoding,example,expected in [('payload_start',0x5280050a,(0,1),40),('extend_crc',0x528001ea,(0,0),None)]:
        fid,= (i for i,fn in enumerate(core['fns']) if fn['name']=={'module':'frame','name':name})
        pc,raw=entries[fid]; ix,=(i for i,w in enumerate(words(raw)) if w==encoding)
        altered=bytearray(raw);struct.pack_into('<I',altered,4*ix,encoding^32)
        for label,body in [('original',raw),('changed',bytes(altered))]:
            source.append(project(image,core,core['fns'][fid],pc,body,f'{label}_{name}'))
        original=f'original_{name} {example[0]} {example[1]}'
        changed=f'changed_{name} {example[0]} {example[1]}'
        goal=f'({original}).1 = true ∧ ({changed}).1 = true ∧ ({original}).2 ≠ ({changed}).2'
        if expected is not None:
            goal+=f' ∧ ({original}).2 = {expected}'
        source.append(f'theorem mutation_{name} : {goal} := by decide +kernel')
        controls[name]=dict(pc=pc+4*ix,original=encoding,replacement=encoding^32,arguments=list(example))
    source.append('end Norito.Release.FramePrimitives.Mutations');out=out.resolve();out.mkdir(parents=True,exist_ok=True)
    proof=compile_module(out,'FramePrimitiveMutations','\n'.join(source)+'\n',[out,PIN/'.lake/build/lib/lean'])
    result=dict(image_sha256=sha(image.data),core_sha256=sha(corefile.read_bytes()),controls=controls,proof_sha256=proof)
    write_json(out/'mutations.json',result);return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('image','core','out'):
        cli.add_argument(name,type=Path)
    args=cli.parse_args();print(run(args.image,args.core,args.out))
