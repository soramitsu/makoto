"""Checked counterexamples and proof-object substitution for portable span caller rows."""
from copy import deepcopy
import json
from pathlib import Path
import struct
import tempfile

from flow import PIN
from macho import Image, require
from norito import sha
from release.acyclic_progress import compile_module
from release.encoder_span_rows import NAMES, rows
from saniwa.verify import native_evidence, portable_goals
from span_calls import bind


DOMAIN = ('Separate typed writer and slice loans, valid layouts, private stack and an abstract returning '
                 'put_span. Each decoded caller forwards its original descriptors and cursor, preserves the '
                 'callee-save state, and returns the signed mode, cursor/failure/marker effects and unit result.')

def check(imagefile, artifact, ofuda, bundle, replay, stage):
    image = Image(imagefile)
    core = json.loads(artifact.read_bytes())
    ids, entries = bind(core), image.core_entries(core)
    target = entries[ids['payload','put_span']][0]
    stage.mkdir(exist_ok=True)
    identities = {}
    observed = []
    proof = ['import Lean','namespace SpanCounterexamples']
    changed = {}
    for name in NAMES:
        entry = entries[ids['encoder',name]]
        pc, code = entry
        full = 'encoder::'+name
        identities[full] = dict(start=pc,machine_sha256=sha(code),instruction_words=len(code)//4)
        observed.extend(rows(name,entry,target))
        location = image.text.offset + pc + 0x3c - image.text.addr
        data = bytearray(image.data)
        word, = struct.unpack_from('<I', data, location)
        require(word in (0x1a9f07e2,0x1a9f17e2), 'different CSET mutation site')
        struct.pack_into('<I', data, location, word ^ 0x1000)
        with tempfile.TemporaryDirectory(dir=stage) as temp:
            file = Path(temp)/'changed.dylib'
            file.write_bytes(data)
            goal = portable_goals("spans", file, artifact)[full]['proposition']
        changed[full] = dict(address=pc+0x3c, word=word, replacement=word ^ 0x1000, image_sha256=sha(data))
        proof.extend([f'theorem {name} : ¬({goal}) := by','  intro all',
                      '  exact (by decide +kernel : _ ≠ _) (all (1 : Fin 3) false false true)'])
    proof.append('end SpanCounterexamples')
    check = compile_module(stage,'SpanCounterexamples','\n'.join(proof)+'\n',[stage,PIN/'.lake/build/lib/lean'])
    altered = deepcopy(core)
    arg = altered['fns'][ids['encoder','advance']]['body'][0]['kind']['Switch']['arms'][1]['body'][0]['kind']['Assign']['src']['Const']
    require(arg == {'Bool':True}, 'unexpected assignment failure mutation site')
    arg['Bool'] = False
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        file = Path(tmp)/'changed.core'
        file.write_text(json.dumps(altered))
        try:
            portable_goals("spans", imagefile, file)
        except ValueError as exc:
            require('different signed cursor/failure/length update' in str(exc), 'unrelated Core mutation refusal')
        else:
            raise ValueError('accepted a changed failed-writer update')
    # Keep the image, Core and source certificate identical while exchanging the proofs.
    swapped = json.loads(bundle.read_bytes())
    a,b = sorted(replay['entries'])
    objects = swapped['evidence']
    objects[a],objects[b] = objects[b],objects[a]
    with tempfile.TemporaryDirectory(dir=stage) as directory:
        path = Path(directory)/'swapped.json'
        path.write_text(json.dumps(swapped))
        try:
            native_evidence(imagefile,artifact,ofuda,stage/'swapped',path,spans=True)
        except ValueError as exc:
            require('W0103' in str(exc) and 'evidence goal differs' in str(exc),
                    'unrelated swapped-object refusal')
        else:
            raise ValueError('accepted exchanged caller objects')
    return dict(entries=identities, observed_rows=observed, changed_native=changed, counterexamples_sha256=check,
                changed_source='encoder::advance failed flag store', swapped_object_control='W0103')
