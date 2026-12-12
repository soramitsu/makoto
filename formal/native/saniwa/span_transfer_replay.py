"""Independently replay both caller transfers and specialize them to the rechecked span callee."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import PIN
from macho import Image, require
from norito import parse_source_verification, sha, write_json
from release.acyclic_progress import compile_module
from release.module_identity import check_archive, objects
from release.span_writer_result import run as prove_callee
from release.string_results import archived
from saniwa.span_transfer_bridge import module
from saniwa.span_transfer_goals import generate
from saniwa.verify import native_evidence
from span_calls import bind
from utf8 import VerificationError


def changed_images(imagefile, artifact, stage):
    image = Image(imagefile)
    core = json.loads(artifact.read_bytes())
    ids, entries = bind(core), image.core_entries(core)
    caller, code = entries[ids['encoder', 'write_field']]
    helper, _ = entries[ids['payload', 'put_span']]
    other, _ = entries[ids['payload', 'put_prefix']]
    words = [w for w, in struct.iter_unpack('<I', code)]
    bl, = (caller+4*i for i,w in enumerate(words) if w >> 26 == 37)
    mov, = (caller+4*i for i,w in enumerate(words) if w == 0xaa0803e1)
    require((other-bl)%4 == 0 and abs(other-bl) < 2**27, 'unencodable alternate target')
    controls = {}
    for label, pc, replacement, reason in (
        ('callee', bl, 0x94000000 | (((other-bl)//4) % 2**26), 'unexpected span call'),
        ('return cursor', helper+0x1d4, 0x8b120281, 'unexpected instruction at +0x1d4'),
        ('cursor argument', mov, 0xaa0903e1, 'different span operands'),
    ):
        data = bytearray(image.data)
        offset = image.text.offset + pc - image.text.addr
        previous, = struct.unpack_from('<I', data, offset)
        require(previous != replacement, 'ineffective '+label+' mutation')
        struct.pack_into('<I', data, offset, replacement)
        with tempfile.TemporaryDirectory(dir=stage) as tmp:
            changed = Path(tmp)/'changed.dylib'
            changed.write_bytes(data)
            try:
                generate(changed, artifact)
            except (VerificationError, ValueError) as exc:
                require(reason in str(exc), 'unrelated refusal for '+label)
            else:
                raise ValueError('accepted changed '+label)
        controls[label] = dict(pc=pc, original=previous, replacement=replacement, diagnostic=reason)
    return controls


def exchanged(image, core, ofuda, evidence, stage):
    bundle = json.loads(evidence.read_bytes())
    terms = bundle['evidence']
    a, b = sorted(terms)
    terms[a], terms[b] = terms[b], terms[a]
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        swapped = Path(tmp)/'swapped.json'
        swapped.write_text(json.dumps(bundle))
        try:
            native_evidence(image, core, ofuda, stage/'swapped', swapped, span_transfer=True)
        except ValueError as exc:
            require('W0103' in str(exc) and 'evidence goal differs' in str(exc), 'unrelated substitution refusal')
        else:
            raise ValueError('accepted exchanged caller transfers')
    return 'W0103'


def qualify(args, stage):
    public, archive = archived(args.public)
    inputs = archive/'inputs'
    image, artifact, ofuda = (inputs/key for key in ('image', 'artifact', 'ofuda'))
    require(artifact.read_bytes() == args.artifact.read_bytes() and ofuda.read_bytes() == args.ofuda.read_bytes(),
            'fresh source verification has different inputs')
    with (stage/'source-replay.log').open('wb') as log:
        subprocess.run([args.kamotsu, '--package', args.package, 'verify', args.ofuda, args.artifact, *args.review_flags], check=True,
                       stdout=log, stderr=subprocess.STDOUT, env=dict(os.environ, KAMOTSU_JOBS=os.environ.get('KAMOTSU_JOBS','10')))
    callee_dir = stage/'callee'
    callee_dir.mkdir()
    callee = prove_callee(args.public, callee_dir)
    write_json(callee_dir/'span-writer.json', callee)
    core = json.loads(artifact.read_bytes())
    entry = Image(image).core_entries(core)[bind(core)['payload', 'put_span']]
    require(callee['image_sha256'] == sha(image.read_bytes()) == public['image_sha256'] and
            callee['start'] == entry[0] and callee['machine_sha256'] == sha(entry[1]) and
            callee['signed'] == public['signed'] and callee['theorem'] == 'Norito.Release.SpanWriter.verified',
            'fresh callee proof has different code, source or theorem')
    source = args.evidence
    if source is None:
        source, _ = native_evidence(image, artifact, ofuda, stage/'produce', span_transfer=True)
    bundle, replay = native_evidence(image, artifact, ofuda, stage/'independent-replay', source, span_transfer=True)
    require(replay['source_certificate'] == public['signed']['ofuda'] and
            replay['image_sha256'] == callee['image_sha256'] and replay['core_sha256'] == sha(artifact.read_bytes()),
            'portable proof belongs to different signed inputs')
    bridge = stage/'bridge'
    bridge.mkdir()
    paths = [bridge, callee_dir, archive, archive/'full-word', PIN/'.lake/build/lib/lean', archive/'block', archive/'block/words']
    check_archive(public, archive, paths)
    check_archive(callee, callee_dir, paths)
    proof = compile_module(bridge, 'SpanTransfer', module(image, artifact), paths)
    compiled = objects(bridge, paths)
    controls = changed_images(image, artifact, stage)
    swap = exchanged(image, artifact, ofuda, bundle, stage)
    check_archive(public, archive, paths)
    check_archive(callee, callee_dir, paths)
    require(replay['bundle_sha256'] == sha(bundle.read_bytes()), 'portable proof bytes changed during replay')
    return dict(replay, proof_directory=stage.name, signed=public['signed'], public_receipt_sha256=sha(args.public.read_bytes()),
                callee=dict(name=callee['entry'], start=callee['start'], machine_sha256=callee['machine_sha256'],
                            theorem=callee['theorem'], prefix_cases=callee['prefix_cases'], checked_words=callee['typed_path_instruction_words'],
                            receipt_sha256=sha((callee_dir/'span-writer.json').read_bytes())),
                theorems=['Norito.Release.SpanTransfer.'+name for name in ('fieldConcrete','bytesConcrete')],
                compiled_modules=compiled, bridge_sha256=proof, changed_image=controls, swapped_objects=swap,
                kernel_counterexamples=['wrongHeapAndCursor','exchangedMode'],
                domain='Separate typed Writer and slice loans, private stack, nonwrapping mapped extents, valid layout, returning Darwin memcpy with its byte-copy effect.',
                portable_scope='Both caller control-flow projections carry the same input heap and cursor into their selected callee. Its returned heap, cursor and tag determine the full result tuple.',
                kernel_scope='The bridge instantiates both replayed propositions with the freshly checked put_span. Every successful payload and prefix byte, all bytes outside the output range, sticky failures and capacity refusals match the original heap and signed result.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('public','ofuda','artifact','out'):
        parser.add_argument(key, type=Path)
    for key in ('package','kamotsu'):
        parser.add_argument('--'+key, type=Path, required=True)
    parser.add_argument('--evidence', type=Path, help='replay an archived pair of portable objects')
    args = parse_source_verification(parser)
    for arg,value in vars(args).items():
        if isinstance(value,Path):
            setattr(args,arg,value.resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=args.out))
    report = qualify(args, stage)
    write_json(stage/'span-transfer.json', report)
    write_json(args.out/'span-transfer.json', report)
    print('Accepted both span caller transfers with their signed callee heap, cursor and byte effects.')
