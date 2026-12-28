"""Bind the linked span and owned Text writers to their signed Core and Lean dependencies."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import binding_digest, check_archive, encoded, objects, run_checker, stale_archive_control
from flow import PIN, linkage, words
from length_write import core_binding, prove, width_partition_lemmas
from macho import Image, require
from norito import digest, sha, write_json
from release import encoder_span_result
from release.acyclic_progress import compile_module
from release.composition_source import bind_source, signed_clauses
from release.normal_effects import proof_directory
from span_calls import bind
from text_object import call
from utf8 import Routine

PATHS = HERE / 'span_paths'
WRAPPERS = ('write_field', 'write_bytes')
PREFIX_WRITERS = {
    'payload': {'put_prefix', 'write_length', 'write_count', 'write_tag'},
    'encoder': {'write_length', 'write_count', 'write_tag'},
}


def native(mode, request):
    return json.loads(run_checker('release/span_paths', [mode], [encoded(request)]))


def bind_prefix(core):
    names = {
        'payload': PREFIX_WRITERS['payload'] | {'put_le', 'fits', 'length_size', 'varint_width',
                                                'prefix_width', 'write_word', 'scalar_width'},
        'encoder': PREFIX_WRITERS['encoder'] | {'advance'},
    }
    fns = [f for f in core['fns'] if f['name']['name'] in names.get(f['name']['module'], ())]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in
             ('Layout', 'Option', 'Writer') for k in ('Struct', 'Enum'))]
    require(binding_digest(core, [fns, types]) == '8d6166c78cac9e1c7938fe04da6275c2fd1217c059cd949720882af96a01e811',
            'release prefix writer Core or ABI changed')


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
    prove(width_partition_lemmas() + lemmas, out)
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
    target = call(routine, 0x224 if text else 0x1d0)
    require(target in targets, 'wrong release bulk copy import')
    return target


def copy_tail(routine, text, imports):
    kind = 'text' if text else 'span'
    memcpy = copy_import(routine, text, imports)
    request = dict(pc=routine.base, code=routine.words, memcpy=memcpy)
    routine.seen.update(native('tail-' + kind, request))


def check_bulk(image, core, out):
    """Replay the prefix width and capacity lemmas used by the container proof."""
    core_binding(core)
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
    prove(lemmas, out)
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
    core_binding(core)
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
    encoder = encoder_span_result.text_checks(stage, core, entries, ids, paths)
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


def main():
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
