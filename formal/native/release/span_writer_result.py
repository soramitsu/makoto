"""Bind the linked span and owned Text writers to their signed Core and Lean dependencies."""
import argparse
import struct
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import check_archive, encoded, objects, run_checker, stale_archive_control
from macho import PIN, linkage, words
from native_suite import bind_writer, linked_address, width_partition_lemmas, writer_proof
from macho import Image, require
from norito import bind_source, signed_clauses, digest, sha, write_json
from release.acyclic_progress import compile_module
from release.normal_effects import proof_directory
from utf8 import Routine

PATHS = HERE / 'span_paths'
WRAPPERS = ('write_field', 'write_bytes')
PREFIX_WRITERS = {
    'payload': {'put_prefix', 'write_length', 'write_count', 'write_tag'},
    'encoder': {'write_length', 'write_count', 'write_tag'},
}


def bind(core):
    """Check both independent span pins before using Core IDs."""
    from native_suite import select_calls

    data = run_checker("checked_calls", ["bind"], [select_calls("span", core)])
    return {tuple(k.split("::")): i for k, i in json.loads(data).items()}


def encoder_rows(routine, name, target):
    entry = dict(name=name, base=routine.base, code=routine.words, target=target)
    return json.loads(run_checker("encoder_calls", [], [encoded(dict(routines=[entry]))]))


def native(mode, request):
    return json.loads(run_checker('release/span_paths', [mode], [encoded(request)]))


def bind_prefix(core):
    selected = run_checker("core_tables", ["select"], [encoded(core), (HERE / "field_trace/prefix.json").read_bytes()])
    run_checker("release/field_trace", ["bind-prefix"], [selected])


def prefix_paths(mode, rows):
    return json.loads(run_checker('release/prefix_writers', [mode], [encoded(rows)]))


def check_prefix_writers(image, core, out):
    bind_prefix(core)
    entries = image.core_entries(core)
    rows = []
    for i, fn in enumerate(core['fns']):
        mod, name = fn['name']['module'], fn['name']['name']
        if name in PREFIX_WRITERS.get(mod, ()):
            rows.append([mod + '::' + name, words(entries[i][1])])
    counts, lemmas = prefix_paths('writers', rows)
    writer_proof(width_partition_lemmas() + lemmas, out)
    return counts


def preflight(routine, text):
    kind = 'text' if text else 'span'
    request = dict(pc=routine.base, code=routine.words, memcpy=0)
    routine.seen.update(native('preflight-' + kind, request))


def copy_import(routine, text, imports):
    targets = [pc for pc, name in imports.items() if name == '_memcpy']
    require(targets, 'wrong release bulk copy import')
    if len(targets) == 1:
        return targets[0]
    # A linked image may contain several stubs for the same symbol.
    target = linked_address(routine, 0x224 if text else 0x1d0)
    require(target in targets, 'wrong release bulk copy import')
    return target


def copy_tail(routine, text, imports):
    kind = 'text' if text else 'span'
    memcpy = copy_import(routine, text, imports)
    request = dict(pc=routine.base, code=routine.words, memcpy=memcpy)
    routine.seen.update(native('tail-' + kind, request))


def check_bulk(image, core, out):
    """Replay the prefix width and capacity lemmas used by the container proof."""
    bind_writer(core)
    ids = bind(core)
    entries = image.core_entries(core)
    imports, _ = linkage(image)
    rows = {}
    lemmas = width_partition_lemmas()
    for module, name, kind in (('payload', 'put_span', 'span'), ('text', 'write', 'text')):
        pc, body = entries[ids[module, name]]
        routine = Routine(pc, body)
        target = copy_import(routine, kind == 'text', imports)
        seen, guards = native('bulk-' + kind, dict(pc=pc, code=routine.words, memcpy=target))
        rows[module + '::' + name] = len(seen)
        lemmas.extend(guards)
    lemmas.append((PATHS/'container.lean.inc').read_text())
    writer_proof(lemmas, out)
    return rows


def lift(start, body, imports, *, kind='span', modules=False):
    """Saniwa needs the same preflight and instruction observations as the release."""
    memcpy, = [address for address, name in imports.items() if name == '_memcpy']
    data = dict(pc=start, code=words(body), memcpy=memcpy,
                tests=json.loads((PATHS/'edits.json').read_bytes())[kind])
    if not modules:
        return native('audit-'+kind, data)
    if kind == 'text':
        data['rows'] = (HERE/'text_writer_rows.lean.inc').read_text()
    else:
        data.update(rows=(PATHS/'rows.lean.inc').read_text(),
                    path=(PATHS/'path.lean.inc').read_text(),
                    length=(HERE.parent/'LengthWrite.lean.inc').read_text())
    return native(kind, data)


def signed_control(core, ids, kind):
    """Feed the changed Core through the same signed-clause printer as the original."""
    wrong = dict(core, fns=list(core['fns']))
    if kind == 'caller':
        names = WRAPPERS
    else:
        names = ('write',) if kind == 'text' else ('put_span',)
    for name in names:
        fid = ids['text' if kind == 'text' else 'payload', name]
        fn = core['fns'][fid]
        wrong['fns'][fid] = dict(fn, ensures=native('changed', dict(name=name, ensures=fn['ensures'])))
    if kind == 'caller':
        clauses = '\n'.join(signed_clauses(wrong, name) for name in names)
    else:
        clauses = signed_clauses(wrong, kind+'-write')
    raw = (PATHS/(kind+'_control.lean.inc')).read_text().replace('SIGNED', clauses)
    return raw.removesuffix('\n') if kind == 'text' else raw


def inputs(archive):
    inp = archive/'inputs'
    image = Image(inp/'image')
    raw = (inp/'core').read_bytes()
    source = bind_source(image, raw, (inp/'artifact').read_bytes(), (inp/'ofuda').read_bytes(),
                         (inp/'source-replay.jsonl').read_bytes())
    return image, raw, json.loads(raw), source


def dependencies(stage, archive):
    return [stage, archive, archive/'full-word', PIN/'.lake/build/lib/lean',
            archive/'block', archive/'block/words']


def run(public_file, stage):
    public = json.loads(public_file.read_bytes())
    archive = proof_directory(public_file, public)
    require(public == json.loads((archive/'utf8-result.json').read_bytes()), 'different public byte-slice model')
    image, raw, core, source = inputs(archive)
    inp = archive/'inputs'
    definitions = (inp/'definitions').read_bytes()
    require(public['image_sha256'] == sha(image.data) and
            digest('definitions', definitions) == json.loads((inp/'ofuda').read_bytes())['definitions'] and
            (archive/'block/MakotoPkg/Defs.lean').read_bytes() == definitions,
            'different signed image or declarations')
    machine = 'audit/Norito/Utf8Machine.olean'
    require((PIN/'.lake/build/lib/lean'/machine).read_bytes() == (archive/'block'/machine).read_bytes(),
            'different audited byte-slice machine')
    paths = dependencies(stage, archive)
    check_archive(public, archive, paths)
    bind_writer(core)
    ids = bind(core)
    start, body = image.core_entries(core)[ids['payload', 'put_span']]
    imports, _ = linkage(image)
    seen, controls, (rows, path) = lift(start, body, imports, modules=True)
    signed = signed_clauses(core, 'span-write')
    sources = {
        'NoritoRadix': (PIN/'audit/NativeProof/NoritoRadix.lean.inc').read_text(),
        'SpanPrefixSource': (HERE/'span_prefix_source.lean.inc').read_text(),
        'SpanHeap': (HERE/'span_heap.lean.inc').read_text(),
        'SpanRows': rows,
        'SpanPath': path,
        'SpanWriter': (HERE/'span_writer_result.lean.inc').read_text().replace('SIGNED_POST', signed),
        'SpanWriterControl': signed_control(core, ids, 'span'),
    }
    modules = {name: compile_module(stage, name, text, paths) for name, text in sources.items()}
    check_archive(public, archive, paths)
    compiled = objects(stage, paths)
    stale = stale_archive_control(stage, paths)
    return dict(compiled_modules=compiled, stale_module_control=stale, image_sha256=sha(image.data),
                machine_sha256=sha(body), core_sha256=sha(raw), signed=source,
                source_postcondition_sha256=sha(signed.encode()), proof_directory=stage.name, modules=modules,
                byte_model_receipt_sha256=sha(public_file.read_bytes()), entry='payload::put_span', start=start,
                typed_path_instruction_words=len(seen), function_words=len(body)//4, prefix_cases=11,
                mutation_controls=controls, source_mutation='insufficient capacity inequality',
                theorem='Norito.Release.SpanWriter.verified',
                domain='Mapped, disjoint Darwin ARM64 byte slices with representable ends and a returning memcpy.')


def run_callers(public_file, span_file, stage):
    public = json.loads(public_file.read_bytes())
    archive = proof_directory(public_file, public)
    span = json.loads(span_file.read_bytes())
    writer = proof_directory(span_file, span)
    require(span == json.loads((writer/'span-writer.json').read_bytes()), 'changed archived span receipt')
    replayed = stage/'span'
    replayed.mkdir()
    proof = run(public_file, replayed)
    require({k:v for k,v in proof.items() if k != 'proof_directory'} ==
            {k:v for k,v in span.items() if k != 'proof_directory'}, 'span checker produced a different result')
    write_json(replayed/'span-writer.json', proof)
    image = Image(archive/'inputs/image')
    core = json.loads((archive/'inputs/core').read_bytes())
    ids = bind(core)
    book = image.core_entries(core)
    target, helper = book[ids['payload', 'put_span']]
    require(target == proof['start'] and sha(helper) == proof['machine_sha256'], 'wrong span callee')
    entries, data = {}, dict(target=target)
    for name in WRAPPERS:
        start, body = book[ids['payload', name]]
        entries[name] = dict(start=start, instructions=len(body)//4, machine_sha256=sha(body))
        data[name] = dict(pc=start, code=words(body))
    rows, controls = native('callers', data)
    signed = '\n\n'.join(signed_clauses(core, name) for name in WRAPPERS)
    src = (HERE/'span_caller_result.lean.inc').read_text().replace('SIGNED', signed).replace('ROWS', str(rows))
    paths = [stage, *dependencies(replayed, archive)]
    check_archive(span, writer, [writer, *paths])
    module = compile_module(stage, 'SpanCaller', src, paths)
    control = compile_module(stage, 'SpanCallerControl', signed_control(core, ids, 'caller'), paths)
    return dict(compiled_modules=objects(stage, paths), signed=proof['signed'], image_sha256=sha(image.data),
                entries=entries, proof_directory=stage.name, span_receipt_sha256=sha(span_file.read_bytes()),
                replayed_span_directory=replayed.name, observed_rows=rows, native_mutations=controls,
                signed_mutations=['field prefix layout', 'byte prefix layout'], signed_control_sha256=control,
                theorem='Norito.Release.SpanCaller.verified', module_sha256=module, domain=proof['domain'])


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


def writer_check(mode, request):
    return json.loads(run_checker('release/writer_source', [mode], [encoded(request)]))


def source_inputs(core, ids, names):
    requests = [dict(name=name, encoder=ids['encoder', name], payload=ids.get(('payload', name)))
                for name in names]
    return writer_check('select', dict(core=core, requests=requests, advance=ids['encoder', 'advance']))


def encoder_report(kind, entries, ids, observed, target, theorem, control, **checks):
    linked = {}
    for name, row in observed.items():
        base, code = entries[ids['encoder', name]]
        linked[name] = dict(row, base=base, code=code.hex())
    return writer_check('report-' + kind, dict(entries=linked, target=target, theorem=theorem,
                                               control=control, **checks))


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
    return writer_check('modules', inputs)


def text_checks(stage, core, entries, ids, paths):
    """Cross-check the owned Text observations with the independent register interpreter."""
    from utf8 import Routine

    def reference(entry):
        routine = Routine(*entry)
        # The flag is unused by this operation. Compare the flag-zero
        # rows in the independent forwarding table.
        return encoder_rows(routine, "write_text", target)[::2]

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
    return encoder_report('text', entries, ids, {'write_text': observed}, target, proof, control)


def run_encoder(public_file, span_file, callers_file, stage, *, string=False):
    from release.string_results import archived

    receipts = [public_file, span_file, callers_file]
    dependencies = [archived(path) for path in receipts]
    hashes = [sha(path.read_bytes()) for path in receipts]
    (public, archive), (span, writer), (callers, wrappers) = dependencies
    if string:
        copies = [(folder / path.name).read_bytes().hex() for path, (_, folder) in
                  zip(receipts, dependencies, strict=True)]
        published = [path.read_bytes().hex() for path in receipts]
        writer_check('archive', dict(string=True, copies=copies, published=published))
    else:
        replay = json.loads((wrappers / 'span/span-writer.json').read_bytes())
        writer_check('archive', dict(string=False, nested=replay, span=span))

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
    names = ('write_string',) if string else WRAPPERS
    linked = {}
    for name in ('put_span', *names):
        pc, code = entries[ids['payload', name]]
        linked[name] = dict(pc=pc, sha256=sha(code))
    evidence = dict(public=public, span=span, callers=callers, image=sha(image.data), signed=signed,
                    hashes=hashes, linked=linked, string=string)
    report = writer_check('dependencies', evidence)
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
                  compiled_modules=objects(stage, paths), stale_module_control=stale_archive_control(stage, paths))
    after = [sha(path.read_bytes()) for path in receipts]
    report.update(encoder_report(kind, entries, ids, observed, target, proof, control, utf=utf,
                                 hashes=hashes, after=after))
    return report


def run_text(public_file, out):
    public = json.loads(public_file.read_bytes())
    archive = proof_directory(public_file, public)
    image, raw, core, source = inputs(archive)
    ids, entries = bind(core), image.core_entries(core)
    start, body = entries[ids['text', 'write']]
    imports, _ = linkage(image)
    seen, changes, table = lift(start, body, imports, kind='text', modules=True)
    stage = new_stage(out)
    span = stage/'span'
    span.mkdir()
    dependency = run(public_file, span)
    require(dependency['image_sha256'] == sha(image.data) and dependency['signed'] == source,
            'different native image or signed source for shared byte and prefix semantics')
    write_json(span/'span-writer.json', dependency)
    paths = [stage, *dependencies(span, archive)]
    rows = compile_module(stage, 'TextRows', table, paths)
    check_archive(dependency, span, paths)
    post = signed_clauses(core, 'text-write')
    theorem = compile_module(stage, 'TextWriter',
                             (HERE/'text_writer_result.lean.inc').read_text().replace('SIGNED_POST', post), paths)
    control = compile_module(stage, 'TextWriteControl', signed_control(core, ids, 'text'), paths)
    encoder = text_checks(stage, core, entries, ids, paths)
    result = dict(public_receipt_sha256=sha(public_file.read_bytes()), encoder=encoder,
                  image_sha256=sha(image.data), source=source, core_sha256=sha(raw),
                  entry='text::write', start=start, machine_sha256=sha(body), function_words=len(body)//4,
                  reached_instruction_words=len(seen), prefix_classes=4, mutation_controls=changes,
                  proof_directory=stage.name, signed_post_sha256=sha(post.encode()), row_module_sha256=rows,
                  proof_sha256=theorem, source_mutation_sha256=control,
                  span_receipt_sha256=sha((span/'span-writer.json').read_bytes()),
                  theorem='Norito.Release.TextWriter.verified',
                  domain='Darwin arm64 mapped nonwrapping disjoint Text and output with a returning memcpy.')
    check_archive(dependency, span, paths)
    check_archive(public, archive, paths)
    result['compiled_modules'] = objects(stage, paths)
    result['stale_module_control'] = stale_archive_control(stage, paths)
    write_json(stage/'text-writer.json', result)
    write_json(out/'text-writer.json', result)
    return result


def new_stage(out):
    out.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))


def encoder_main():
    cli = argparse.ArgumentParser(prog='encoder_span_result.sh',
                                  description='Replay signed encoder calls against the linked Writer.')
    cli.add_argument('--string', action='store_true', help='use a String caller receipt and check write_string')
    for key in ('public', 'span', 'callers', 'out'):
        cli.add_argument(key, type=Path)
    args = cli.parse_args(sys.argv[2:])
    stage = new_stage(args.out)
    receipt = run_encoder(args.public, args.span, args.callers, stage, string=args.string)
    filename = 'encoder-string.json' if args.string else 'encoder-spans.json'
    write_json(stage / filename, receipt)
    write_json(args.out / filename, receipt)
    if args.string:
        print(receipt['entry'], receipt['machine_words'], receipt['discriminant_cases'], len(receipt['compiled_modules']))
    else:
        print('Replayed encoder::write_field and encoder::write_bytes')


def main():
    if sys.argv[1:2] == ['--encoder']:
        return encoder_main()
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--text', action='store_true', help='verify the owned Text writer')
    mode.add_argument('--callers', action='store_true', help='verify both public wrappers and their callee')
    cli.add_argument('public', type=Path, help='utf8-result.json for the linked signed image')
    cli.add_argument('span', type=Path, nargs='?', help='verified span-writer.json with --callers')
    cli.add_argument('out', type=Path)
    args = cli.parse_args()
    if args.callers != (args.span is not None):
        cli.error('supply span-writer.json only with --callers')
    if args.text:
        result = run_text(args.public, args.out)
        print(result['entry'], result['reached_instruction_words'], len(result['mutation_controls']))
        encoder = result['encoder']
        print(encoder['entry'], encoder['machine_words'], len(encoder['mutation_controls']))
        return
    stage = new_stage(args.out)
    if args.callers:
        result = run_callers(args.public, args.span, stage)
        name = 'span-callers.json'
    else:
        result = run(args.public, stage)
        name = 'span-writer.json'
    write_json(stage/name, result)
    write_json(args.out/name, result)
    if args.callers:
        print('Replayed signed write_field and write_bytes on all three layouts')
    else:
        print(result['entry'], result['prefix_cases'], result['typed_path_instruction_words'])


if __name__ == '__main__':
    main()
