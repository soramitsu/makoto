"""Refute modified physical operands, target PCs and Core layout selection in portable tail-call proofs."""
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from saniwa.tail_goals import generate, source_argument


def check(imagefile, corefile, out):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    entries = {f"{core['fns'][i]['name']['module']}::{core['fns'][i]['name']['name']}": (pc, raw)
               for i, (pc, raw) in image.core_entries(core).items()}
    out.mkdir(parents=True, exist_ok=True)
    source = ['import Lean', 'set_option maxRecDepth 8192', 'set_option maxHeartbeats 500000']
    receipts = []

    def reject(label, claim, observer, arg3):
        source.extend([f'theorem {label} : ¬ ({claim}) := by',
                       '  intro agreed',
                       f'  have sample := agreed (fun r => if r=0 then 4096 else if r=3 then {arg3} else 0) 16384',
                       '    (fun a => (a+1).setWidth 8)',
                       f'  have difference := congrArg (fun z => {observer}) sample',
                       '  exact (by decide +kernel : _ ≠ _) difference',
                       f'#print axioms {label}'])

    for label, name, index, diff, result, layout in [
        ('frameLimit', 'frame::inspect_header', 0, 1<<5, 2, 0),
        ('sliceLength', 'literal::checksum', 0, 1<<10, 1, 0),
        ('wrongLengthRegister', 'literal::checksum', 0, 1, 1, 0),
        ('wrongLayout', 'payload::read_count', 0, 1<<10, 3, 2),
        ('conditionPolarity', 'payload::read_length', 1, 1<<12, 3, 1),
        ('wrongTail', 'payload::read_length', 2, 1, None, 0),
    ]:
        pc, code = entries[name]
        old = words(code)[index]
        data = bytearray(image.data)
        struct.pack_into('<I', data, image.text.offset+pc+4*index-image.text.addr, old ^ diff)
        changed = out / (label+'.dylib')
        changed.write_bytes(data)
        claim = generate(changed, corefile)[name]['proposition']
        reject(label, claim, 'z.1' if result is None else f'z.2.1 {result}', layout)
        receipts.append(dict(name=name, property=label, pc=pc+4*index, old=old, new=old^diff, image_sha256=sha(data)))

    # X8 carries an indirect result on Darwin. A ninth integer argument uses the stack.
    owners = image.core_entries(core)
    wrapper, = (f for f in core['fns'] if f['name'] == {'module':'payload','name':'read_count'})
    abi_controls = []
    for side in ('wrapper', 'callee', 'enum'):
        altered = deepcopy(core)
        fn = next(f for f in altered['fns'] if f['name'] == wrapper['name'])
        target = altered['fns'][fn['body'][-2]['kind']['Call']['callee']['Fn']]
        if side == 'enum':
            idx = fn['locals'][3]['ty']['Enum']
            altered['types'][idx]['Enum']['variants'].append('Extra')
        else:
            params = (fn if side == 'wrapper' else target)['params']
            params.extend([params[-1]]*(9-len(params)))
        try:
            source_argument(altered, fn, owners)
        except ValueError as exc:
            message = str(exc)
            require(('unsupported tail argument type' if side == 'enum' else 'stack-passed arguments') in message,
                    'unexpected tail ABI control rejection')
            abi_controls.append({'input':side, 'rejection':message})
        else:
            raise ValueError('accepted unsupported tail ABI '+side)

    fn, = (f for f in core['fns'] if f['name'] == {'module':'payload','name':'read_count'})
    variant = fn['body'][0]['kind']['Let']['rv']['Variant']
    require(variant['index']==2, 'wrong source mutation site')
    variant['index'] = 1
    altered = out/'count-layout.core.json'
    altered.write_text(json.dumps(core))
    reject('changedSourceLayout', generate(imagefile, altered)['payload::read_count']['proposition'], 'z.2.1 3', 2)
    proof = compile_module(out.resolve(), 'TailCounterexamples', '\n'.join(source)+'\n', [out.resolve()])
    result = dict(image_sha256=sha(image.data), core_sha256=sha(corefile.read_bytes()), native_mutations=receipts,
                  rejected_abi_shapes=abi_controls,
                  changed_core_sha256=sha(altered.read_bytes()), proof_sha256=proof)
    write_json(out/'tail-controls.json', result)
    return result
