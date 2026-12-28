"""Replay linked field, byte-slice and String encoder proofs against the signed Writer clauses."""
import argparse
from itertools import product
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import check_archive, encoded, objects, run_checker, stale_archive_control
from flow import PIN, words
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.string_results import archived
from span_calls import bind

NAMES = ('write_field', 'write_bytes')


def observe(name, entry, target, *, utf=None, controls=False):
    address, code = entry
    inputs = dict(name=name, base=address, code=words(code), target=target, utf=utf)
    if controls:
        plans = json.loads((HERE / 'writer_trace/controls.json').read_bytes())
        inputs['tests'] = [] if name == 'write_text' else plans[name]
    return json.loads(run_checker('release/writer_trace', [], [encoded(inputs)]))


def rows(name, entry, target):
    # Saniwa also asks for the changed rows when replaying counterexamples.
    return observe(name, entry, target)['rows']


def source_inputs(core, ids, names):
    jobs = []
    for name in names:
        fn = core['fns'][ids['encoder', name]]
        job = dict(name=name, ensures=fn['ensures'])
        if name != 'write_text':
            job.update(body=fn['body'], payload=ids['payload', name])
        jobs.append(job)
    writers = [[field['name'] for field in t['Struct']['fields']] for t in core['types']
               if t.get('Struct', {}).get('name') == {'module': 'encoder', 'name': 'Writer'}]
    return dict(specs=[f['name'] for f in core['spec_fns']], writers=writers,
                advance=ids['encoder', 'advance'], jobs=jobs)


def source_call(core, ids, name):
    inputs = source_inputs(core, ids, [name])
    return run_checker('release/writer_source', ['call'], [encoded(inputs)]).decode()


def modules(kind, core, ids, entries, target, observations):
    inputs = source_inputs(core, ids, observations)
    if kind == 'span':
        inputs.update(machine=(HERE / 'encoder_span_machine.lean.inc').read_text(), target=target)
    for job in inputs['jobs']:
        name = job['name']
        job['rows'] = observations[name]['rows']
        if kind == 'span':
            pc, raw = entries[ids['encoder', name]]
            job.update(base=pc, code=words(raw))
    inputs.update(source=(HERE / f'encoder_{kind}_result.lean.inc').read_text(),
                  control=(HERE / f'writer_source/{kind}_control.lean.inc').read_text())
    return json.loads(run_checker('release/writer_source', ['modules'], [encoded(inputs)]))


def text_checks(stage, core, entries, ids, paths):
    """Cross-check the owned Text observations with the independent register interpreter."""
    from encoder_calls import trace
    from utf8 import Routine

    def reference(entry):
        routine = Routine(*entry)
        cases = [trace(routine, 'write_text', target, layout, failed, marked, ok, 0)
                 for layout, failed, marked, ok in product(range(3), range(2), range(2), range(2))]
        require(len(routine.seen) == len(routine.words), 'uninterpreted encoder::write_text instruction')
        return cases

    target = entries[ids['text', 'write']][0]
    entry = entries[ids['encoder', 'write_text']]
    observed = observe('write_text', entry, target, controls=True)
    require(reference(entry) == observed['rows'], 'different owned Text encoder observations')
    base, raw = entry
    for edit in observed['controls']:
        changed = bytearray(raw)
        struct.pack_into('<I', changed, edit['pc'] - base, edit['new'])
        try:
            reference((base, changed))
        except (ValueError, KeyError) as error:
            edit['reason'] = str(error)
        else:
            raise ValueError('independent interpreter accepted a changed Text encoder')
    source, negative = modules('text', core, ids, entries, target, {'write_text': observed})
    proof = compile_module(stage, 'EncoderText', source, paths)
    control = compile_module(stage, 'EncoderTextControl', negative, paths)
    return dict(entry='encoder::write_text', start=base, callee=target, machine_sha256=sha(raw),
                machine_words=len(raw)//4, discriminant_cases=len(observed['rows']), proof_sha256=proof,
                source_mutation_sha256=control, mutation_controls=observed['controls'],
                theorem='Norito.Release.EncoderText.verified')


def run(public_file, span_file, callers_file, stage, *, string=False):
    receipts = [public_file, span_file, callers_file]
    dependencies = [archived(path) for path in receipts]
    hashes = [sha(path.read_bytes()) for path in receipts]
    (public, archive), (span, writer), (callers, wrappers) = dependencies
    if string:
        for path, (_, directory) in zip(receipts, dependencies, strict=True):
            require((directory / path.name).read_bytes() == path.read_bytes(), 'changed input receipt')
    else:
        replay = json.loads((wrappers / 'span/span-writer.json').read_bytes())
        require({k: v for k, v in replay.items() if k != 'proof_directory'} ==
                {k: v for k, v in span.items() if k != 'proof_directory'}, 'different nested span proof')

    inputs = archive / 'inputs'
    raw = (inputs / 'core').read_bytes()
    image = Image(inputs / 'image')
    cert = (inputs / 'ofuda').read_bytes()
    signed = bind_source(image, raw, (inputs / 'artifact').read_bytes(), cert, (inputs / 'source-replay.jsonl').read_bytes())
    defs = (inputs / 'definitions').read_bytes()
    require(digest('definitions', defs) == json.loads(cert)['definitions'] and
            defs == (archive / 'block/MakotoPkg/Defs.lean').read_bytes(), 'different signed declarations')
    core = json.loads(raw)
    ids = ({(fn['name']['module'], fn['name']['name']): i for i, fn in enumerate(core['fns'])}
           if string else bind(core))
    entries = image.core_entries(core)
    names = ('write_string',) if string else NAMES
    linked = {}
    for name in ('put_span', *names):
        pc, code = entries[ids['payload', name]]
        linked[name] = dict(pc=pc, sha256=sha(code))
    evidence = dict(public=public, span=span, callers=callers, image=sha(image.data), signed=signed,
                    hashes=hashes, linked=linked, string=string)
    report = json.loads(run_checker('release/writer_source', ['dependencies'], [encoded(evidence)]))
    target = linked['put_span']['pc']
    utf = entries[ids['simdutf8', 'valid_utf8']][0] if string else None
    observed = {name: observe(name, entries[ids['encoder', name]], target, utf=utf, controls=True)
                for name in names}
    kind = 'string' if string else 'span'
    paths = [stage, wrappers, wrappers / ('fixed' if string else 'span'), writer, archive, archive / 'full-word',
             PIN / '.lake/build/lib/lean', archive / 'block', archive / 'block/words']
    for receipt, directory in dependencies:
        check_archive(receipt, directory, paths)
    source, negative = modules(kind, core, ids, entries, target, observed)
    module = 'Encoder' + kind.title()
    proof = compile_module(stage, module, source, paths)
    control = compile_module(stage, module + 'Control', negative, paths)
    for receipt, directory in dependencies:
        check_archive(receipt, directory, paths)
    report.update(proof_directory=stage.name, signed=signed, image_sha256=sha(image.data),
                  compiled_modules=objects(stage, paths), stale_module_control=stale_archive_control(stage, paths),
                  span_receipt_sha256=hashes[1])
    require([sha(path.read_bytes()) for path in receipts] == hashes, 'receipts changed during encoder replay')
    if string:
        address, code = entries[ids['encoder', 'write_string']]
        row = observed['write_string']
        report.update(start=address, machine_sha256=sha(code), machine_words=len(code)//4,
                      discriminant_cases=len(row['rows']), native_mutations=row['controls'], proof_sha256=proof,
                      source_control_sha256=control, validator_receipt_sha256=hashes[0], string_receipt_sha256=hashes[2],
                      native_callees={'simdutf8::valid_utf8': utf, 'payload::put_span': target})
    else:
        functions = {}
        for name, row in observed.items():
            address, code = entries[ids['encoder', name]]
            functions['encoder::' + name] = dict(start=address, machine_sha256=sha(code), instruction_words=len(code)//4,
                                                discriminant_cases=len(row['rows']), native_mutations=row['controls'])
        report.update(entries=functions, native_callee={'payload::put_span': target}, module_sha256=proof,
                      signed_control_sha256=control, observed_rows=[x for row in observed.values() for x in row['rows']],
                      public_receipt_sha256=hashes[0], caller_receipt_sha256=hashes[2])
    return report


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--string', action='store_true', help='use a String caller receipt and check write_string')
    for key in ('public', 'span', 'callers', 'out'):
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=args.out.resolve()))
    receipt = run(args.public, args.span, args.callers, stage, string=args.string)
    filename = 'encoder-string.json' if args.string else 'encoder-spans.json'
    write_json(stage / filename, receipt)
    write_json(args.out / filename, receipt)
    if args.string:
        print(receipt['entry'], receipt['machine_words'], receipt['discriminant_cases'], len(receipt['compiled_modules']))
    else:
        print('Replayed encoder::write_field and encoder::write_bytes')
