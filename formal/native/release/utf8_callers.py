"""Compose the linked byte-taking payload string callers and their physical UTF-8 validator."""
import argparse
from itertools import product
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from collection_calls import Ptr, value_of
from flow import PIN
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.container_spans import StringRead
from span_calls import Caller, bind
from utf8 import Routine, VerificationError


class Stores:
    def store(self, pos, data):
        require(pos.area=='stack' or self.read_string and pos.area=='out','unexpected store outside stack or reader reply')
        super().store(pos,data)


class Writer(Stores,Caller):
    pass


class Reader(Stores,StringRead):
    pass


def records(name, address, body, targets):
    routine = Routine(address,body)
    rows = []
    if name=='read_string':
        for layout,present,rel,utf in product(range(3),range(2),(-1,0,1),range(2)):
            able = int(present and rel<=0)
            state = Reader((layout,0,0,0,able,utf,0,0),present,rel)
            state.exec(routine,targets)
            state.verify()
            reply = state.read(Ptr('out'),24)
            tag,start,end = [value_of(reply[i:i+8]) for i in (0,8,16)]
            require(tag in (0,1) and start in (0,'fieldStart') and end in (0,'fieldEnd'), 'unexpected reader return')
            rows.append(int('utf' in state.events) + 2*int('span' in state.events) + 4*tag +
                        8*int(start=='fieldStart') + 16*int(end=='fieldEnd'))
    else:
        for layout,put,utf in product(range(3),range(2),range(2)):
            state = Writer('payload','write_string',layout,0,0,0,put,utf,0,0)
            state.exec(routine,targets)
            state.verify()
            tag,end=state.x[0],state.x[1]
            require(tag in (0,1) and end in (0,'final'), 'unexpected writer return')
            rows.append(int('utf' in state.events) + 2*int('span' in state.events) + 4*tag + 8*int(end=='final'))
    require(routine.seen==set(range(0,len(body),4)),name+' contains unchecked instructions')
    return rows


def lift(image,core):
    ids = bind(core)
    raw = image.core_entries(core)
    targets = {label:raw[ids[module,name]][0] for label,module,name in (
        ('get','payload','get_prefix'),('put','payload','put_span'),('utf','simdutf8','valid_utf8'))}
    names=('read_string','write_string')
    functions = {name:raw[ids['payload',name]] for name in names}
    rows = {name:records(name,*functions[name],targets) for name in names}
    changes = [('read_string',0x30,1,'prefix BL'),('read_string',0x44,1<<12,'field fits condition'),
               ('read_string',0x70,1<<16,'validation start'),('read_string',0x78,1,'validator BL'),
               ('read_string',0x88,1<<12,'accepted start'),('read_string',0x90,1,'returned tag'),
               ('write_string',0x2c,1<<5,'validation start'),('write_string',0x30,1,'validator BL'),
               ('write_string',0x34,1<<24,'validation branch'),('write_string',0x4c,1,'span BL'),
               ('write_string',0x64,1<<5,'rejected tag')]
    for name,pc,mask,reason in changes:
        address,body = functions[name]
        changed = bytearray(body)
        op, = struct.unpack_from('<I',body,pc)
        struct.pack_into('<I',changed,pc,op^mask)
        try:
            actual = records(name,address,changed,targets)
        except (VerificationError,ValueError,KeyError,TypeError):
            continue
        require(actual!=rows[name], 'accepted '+name+' mutation '+reason)
    return rows,dict(entries={name:{'address':addr,'instructions':len(code)//4,'machine_sha256':sha(code)} for name,(addr,code) in functions.items()},
                     targets=targets,rejected_mutations=[name+': '+reason for name,_,_,reason in changes])


def run(public,archive,stage):
    require(public==json.loads((archive/'utf8-result.json').read_bytes()) and public['theorem']=='Norito.Release.Utf8Complete.validator',
            'wrong public UTF-8 theorem')
    image = Image(archive/'inputs/image')
    raw = (archive/'inputs/core').read_bytes()
    require(sha(image.data)==public['image_sha256'] and sha(raw)==public['signed']['checked_core_sha256'],
            'caller inputs differ from the qualified library')
    rows,report = lift(image,json.loads(raw))
    src = (HERE/'utf8_callers.lean.inc').read_text().replace('READ_ROWS',str(rows['read_string'])).replace('WRITE_ROWS',str(rows['write_string']))
    roots = [stage,archive,archive/'full-word',archive/'block',archive/'block/words',PIN/'.lake/build/lib/lean']
    proof = compile_module(stage,'Utf8Callers',src,roots)
    return report|dict(public_receipt_sha256=sha((archive/'utf8-result.json').read_bytes()),public_proof_directory=str(archive),
                       image_sha256=sha(image.data),proof_sha256=proof,proof_object_sha256=sha((stage/'Utf8Callers.olean').read_bytes()),
                       theorems=['Norito.Release.Utf8Callers.readPhysical','Norito.Release.Utf8Callers.writePhysical'],
                       remaining_call_results=['payload::get_prefix','payload::put_span'],proof_directory=stage.name)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path)
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    public=json.loads((args.public/'utf8-result.json').read_bytes())
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix='proofs-'))
    result=run(public,(args.public/public['proof_directory']).resolve(),stage)
    write_json(stage/'utf8-callers.json',result)
    write_json(args.out/'utf8-callers.json',result)
