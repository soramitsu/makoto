"""Check the linked string operations and their dependent readers against signed Option clauses."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import binding_digest, encoded, replay, run_checker
from flow import PIN, words
from length_read import prove as prove_prefix
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source, signed_clauses
from release.header_writer import sat_module
from release.normal_effects import proof_directory
from release.utf8_result import audited
from span_calls import bind


def prefix_check(mode, *inputs, template=None):
    files = () if template is None else (template,)
    return json.loads(run_checker('release/prefix_paths', [mode], inputs, trailing=files))


def prefix_decoder(body):
    return prefix_check('container', body, template=HERE/'prefix_paths/bounds.lean.inc')


def check_prefix_containers(image, core, out):
    """Check the decoder and the two public tail calls against the signed Core."""
    names = {'get_prefix', 'read_length', 'read_count', 'read_word', 'get_le', 'scalar_width', 'fits'}
    fns = [f for f in core['fns'] if f['name']['module'] == 'payload' and f['name']['name'] in names]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in
             ('Word', 'Layout', 'Option') for k in ('Struct', 'Enum'))]
    entries = image.core_entries(core)
    routines = {f['name']['name']: entries[i] for i, f in enumerate(core['fns']) if f in fns}
    pc, body = routines['get_prefix']
    request = dict(prefix=pc, binding=binding_digest(core, [fns, types]))
    for name in ('read_length', 'read_count'):
        addr, code = routines[name]
        request[name] = dict(pc=addr, code=words(code))
    wrappers = prefix_check('wrappers', encoded(request))
    actions, props, seen = prefix_decoder(body)
    prove_prefix(actions, out, props)
    return {'payload::get_prefix': len(seen), **wrappers}


def prefix_image(body):
    fixed, action, seen = prefix_check('audit', body)
    offsets = encoded(seen)
    template = HERE/'prefix_flow.lean.inc'
    flow, coverage = prefix_check('flow', body, offsets, template=template)
    rejected = prefix_check('controls', body, offsets, template=template)
    return fixed, action, seen, flow, coverage, rejected


def archived(report_file):
    report = json.loads(report_file.read_bytes())
    directory = proof_directory(report_file, report)
    require(json.loads((directory/report_file.name).read_bytes()) == report, 'different archived receipt')
    return report, directory


def replay_assertion(directory, cnf_hash, lrat_hash):
    cnf, lrat = directory/'problem.cnf', directory/'refutation.lrat'
    require(sha(cnf.read_bytes()) == cnf_hash and sha(lrat.read_bytes()) == lrat_hash,
            'changed reflected bit-vector assertion')
    replay(cnf, lrat)


def utf8_callers(entries, ids):
    package = HERE/'tagged_paths'
    targets = {label:entries[module_id][0] for label,module_id in (
        ('get',ids['payload','get_prefix']), ('put',ids['payload','put_span']),
        ('utf',ids['simdutf8','valid_utf8']))}
    request = dict(targets=targets, template=(HERE/'utf8_callers.lean.inc').read_text(),
                   edits=json.loads((package/'string_edits.json').read_bytes()))
    for name in ('read_string','write_string'):
        pc, body = entries[ids['payload',name]]
        request[name] = dict(pc=pc, code=words(body))
    return json.loads(run_checker('release/tagged_paths', ['utf8'], [encoded(request)]))


def run_utf8_callers(public, archive, stage):
    receipt = (archive/'utf8-result.json').read_bytes()
    require(public == json.loads(receipt) and public['theorem'] == 'Norito.Release.Utf8Complete.validator',
            'wrong public UTF-8 theorem')
    image = Image(archive/'inputs/image')
    raw = (archive/'inputs/core').read_bytes()
    require(sha(image.data) == public['image_sha256'] and sha(raw) == public['signed']['checked_core_sha256'],
            'caller inputs differ from the qualified library')
    core = json.loads(raw)
    source, report = utf8_callers(image.core_entries(core), bind(core))
    paths = [stage,archive,archive/'full-word',archive/'block',archive/'block/words',PIN/'.lake/build/lib/lean']
    proof = compile_module(stage, 'Utf8Callers', source, paths)
    return report | dict(public_receipt_sha256=sha(receipt), public_proof_directory=str(archive),
                         image_sha256=sha(image.data), proof_sha256=proof,
                         proof_object_sha256=sha((stage/'Utf8Callers.olean').read_bytes()),
                         theorems=['Norito.Release.Utf8Callers.readPhysical','Norito.Release.Utf8Callers.writePhysical'],
                         remaining_call_results=['payload::get_prefix','payload::put_span'], proof_directory=stage.name)


def run(public_file, span_file, stage):
    from core_binding import check_archive, objects, stale_archive_control
    public, archive = archived(public_file)
    span, writer = archived(span_file)
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    raw = (inputs/'core').read_bytes()
    certificate = (inputs/'ofuda').read_bytes()
    source = bind_source(image, raw, (inputs/'artifact').read_bytes(), certificate,
                         (inputs/'source-replay.jsonl').read_bytes())
    require(public['signed'] == span['signed'] == source and
            public['image_sha256'] == span['image_sha256'] == sha(image.data) and
            span['byte_model_receipt_sha256'] == sha(public_file.read_bytes()) and
            span['theorem'] == 'Norito.Release.SpanWriter.verified' and
            public['theorem'] == 'Norito.Release.Utf8Complete.validator', 'mismatched signed inputs')
    decls = (inputs/'definitions').read_bytes()
    require(json.loads(certificate)['definitions'] == digest('definitions',decls) and
            decls == (archive/'block/MakotoPkg/Defs.lean').read_bytes(), 'different signed definitions')
    lib = PIN/'.lake/build/lib/lean'
    require((lib/'audit/Norito/Utf8Machine.olean').read_bytes() ==
            (archive/'block/audit/Norito/Utf8Machine.olean').read_bytes(), 'different UTF-8 machine')
    for mod, checksum in span['modules'].items():
        require(sha((writer/(mod+'.lean')).read_bytes()) == checksum, 'changed span-writer module '+mod)
    for mod, checksum in public['modules'].items():
        relative = Path(*mod.split('.')).with_suffix('.lean')
        matches = [p/relative for p in (archive,archive/'full-word',archive/'block',archive/'block/words')
                   if (p/relative).is_file()]
        require(len(matches) == 1 and sha(matches[0].read_bytes()) == checksum, 'changed UTF-8 module '+mod)
    full = public['evidence']['eight_byte_assembly']
    words = json.loads((archive/'block/utf8-block-source.json').read_bytes())
    require(words['source'] == source, 'different block proof')
    replay_assertion(archive/'full-word', full['cnf'], full['lrat'])
    replay_assertion(archive/'block/words', words['cnf_sha256'], words['lrat_sha256'])
    core = json.loads(raw)
    entries = image.core_entries(core)
    ids = bind(core)
    start, body = entries[ids['payload','get_prefix']]
    span_start, span_body = entries[ids['payload','put_span']]
    require(span['start'] == span_start and span['machine_sha256'] == sha(span_body), 'wrong span helper')
    caller_source, callers = utf8_callers(entries, ids)
    require(callers['targets']['get'] == start and callers['targets']['put'] == span_start, 'wrong caller targets')
    fixed, action, checked, flow, coverage, rejected = prefix_image(body)
    fixed_dir = stage/'fixed'
    paths = [stage,fixed_dir,writer,archive,archive/'full-word',lib,archive/'block',archive/'block/words']
    check_archive(public,archive,paths)
    check_archive(span,writer,paths)
    modules = {}

    def compile(name, text):
        modules[name] = compile_module(stage,name,text,paths)

    fixed = audited(fixed, 'PrefixImage', 'Norito.Release.PrefixImage.releaseFixedValue', True)
    fixed_proof = sat_module(fixed_dir,'PrefixImage',fixed,paths)
    compile('PrefixFlow', flow)
    compile('Utf8Callers', caller_source)
    compile('StringSigned',signed_clauses(core, 'strings'))
    compile('PrefixResult',(HERE/'prefix_result.lean.inc').read_text())
    compile('PrefixAction','import PrefixResult\nnamespace Norito.Release.PrefixResult\n'+action+
            '\nend Norito.Release.PrefixResult\n')
    for name, filename in [('PrefixSource','prefix_source'),('PrefixContract','prefix_contract'),
                           ('PrefixNative','prefix_native'),('PrefixPhysical','prefix_physical'),
                           ('PrefixString','prefix_string_result'),('StringWriter','string_writer_verified'),
                           ('StringResults','string_results')]:
        compile(name,(HERE/(filename+'.lean.inc')).read_text())
    check_archive(public,archive,paths)
    check_archive(span,writer,paths)
    compiled=objects(stage,paths)
    stale=stale_archive_control(stage,paths)
    return dict(compiled_modules=compiled, stale_module_control=stale, proof_directory=stage.name, image_sha256=sha(image.data), signed=source,
                validator_receipt_sha256=sha(public_file.read_bytes()), span_writer_receipt_sha256=sha(span_file.read_bytes()),
                entries=callers['entries'] | {'get_prefix':dict(address=start,instructions=len(checked),
                                                               function_words=len(body)//4,machine_sha256=sha(body))},
                modules=modules, prefix_control_flow=coverage, fixed_width_proof=fixed_proof, native_mutations=rejected+callers['rejected_mutations'],
                source_theorems={'payload::get_prefix':['PrefixString.privateSigned','PrefixPhysical.returned','PrefixFlow.coverage'],
                                 'payload::read_string':['StringResults.readString','StringResults.readBytes'],
                                 'payload::write_string':['StringResults.writeString']},
                domain='All layouts and 64-bit cursors on mapped, separate typed slices, private stack and indirect result storage. The span writer requires representable slice ends and a returning Darwin memcpy.')


def run_readers(public_file, span_file, stage, *, lengths=False):
    from core_binding import check_archive, objects, stale_archive_control
    public, archive = archived(public_file)
    span, writer = archived(span_file)
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    raw = (inputs/'core').read_bytes()
    nested = stage/'strings'
    nested.mkdir()
    dependency = run(public_file, span_file, nested)
    flow = dependency['prefix_control_flow']
    require(flow['reachable_words'] + len(flow['unreachable_word_offsets']) ==
            dependency['entries']['get_prefix']['function_words'], 'missing complete prefix flow proof')
    require(dependency['image_sha256'] == sha(image.data), 'different prefix image')
    write_json(nested/'string-results.json', dependency)
    paths = [stage,nested,nested/'fixed',writer,archive,archive/'full-word',
             PIN/'.lake/build/lib/lean',archive/'block',archive/'block/words']
    if lengths:
        check_archive(dependency, nested, paths)
    core = json.loads(raw)
    ids = bind(core)
    linked = image.core_entries(core)
    target = linked[ids['payload','get_prefix']][0]
    package = HERE/'reader_paths'
    mode = 'lengths' if lengths else 'spans'
    names = ('read_length','read_count') if lengths else ('get_span','read_field','read_bytes')
    entries = {}
    request = dict(target=target)

    def native(action, data):
        return json.loads(run_checker('release/reader_paths', [action], [encoded(data)]))

    # The Makoto reader changes the selected clauses. Render each altered
    # Core with the same signed-clause reader used on the original package.
    def alternate(selected):
        fns = list(core['fns'])
        for name in selected:
            i = ids['payload',name]
            clauses = native('layout' if lengths else 'polarity', fns[i]['ensures'])
            fns[i] = dict(fns[i], ensures=clauses)
        return signed_clauses(dict(core, fns=fns), mode)

    for name in names:
        pc, body = linked[ids['payload',name]]
        request[name] = dict(pc=pc, code=words(body))
        entries[name] = dict(start=pc, words=len(body)//4, machine_sha256=sha(body))
        if lengths:
            entries[name]['target'] = target
    if lengths:
        modules = ('LengthSigned','LengthReaders','LengthControls')
        request.update(template=(HERE/'length_readers.lean.inc').read_text(),
                       source=(package/'source.lean.inc').read_text(),
                       difference=(package/'difference.lean.inc').read_text(),
                       length=alternate(['read_length']), count=alternate(['read_count']))
    else:
        modules = ('SpanReadSigned','SpanRead','SpanReadControls')
        request.update(template=(HERE/'span_reader_result.lean.inc').read_text(),
                       control=(package/'span_control.lean.inc').read_text(),
                       edits=json.loads((package/'edits.json').read_bytes()), alternate=alternate(names))
    source, controls, mutations = native(mode, request)
    sources = (signed_clauses(core, mode), source, controls)
    proofs = {name:compile_module(stage, name, text, paths) for name, text in zip(modules, sources)}
    result = dict(signed=dependency['signed'], image_sha256=sha(image.data),
                  proof_directory=stage.name, entries=entries, modules=proofs, native_mutations=mutations,
                  prefix_receipt_sha256=sha((nested/'string-results.json').read_bytes()))
    if lengths:
        for report, path in ((dependency,nested),(span,writer),(public,archive)):
            check_archive(report, path, paths)
        result.update(core_sha256=sha(raw), source_mutations=['lengthModeSource','countModeSource'],
                      theorem='Norito.Release.LengthReaders.verified',
                      domain='Three typed layouts, arbitrary mapped nonwrapping disjoint input, result and private stack, and 64-bit cursors.')
    else:
        result.update(signed_mutations=[name+' None polarity' for name in names],
                      theorem='Norito.Release.SpanRead.verified',
                      domain='Typed layout or private Boolean mode, 64-bit cursors, mapped nonwrapping disjoint input, output and private stack.')
    result['compiled_modules'] = objects(stage, paths)
    if lengths:
        result['stale_module_control'] = stale_archive_control(stage, paths)
    return result


def run_tagged(public_file, span_file, string_file, stage):
    from core_binding import check_archive, objects, stale_archive_control
    public, archive = archived(public_file)
    span, writer = archived(span_file)
    strings, reader = archived(string_file)
    dependencies = [(public,archive),(span,writer),(strings,reader)]
    receipts = [public_file,span_file,string_file]
    fingerprints = [sha(path.read_bytes()) for path in receipts]
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    raw = (inputs/'core').read_bytes()
    core = json.loads(raw)
    cert = (inputs/'ofuda').read_bytes()
    source = bind_source(image,raw,(inputs/'artifact').read_bytes(),cert,(inputs/'source-replay.jsonl').read_bytes())
    require(public['signed']==strings['signed']==span['signed']==source and
            strings['image_sha256']==span['image_sha256']==public['image_sha256']==sha(image.data) and
            strings['validator_receipt_sha256']==span['byte_model_receipt_sha256']==fingerprints[0]
            and strings['span_writer_receipt_sha256']==fingerprints[1], 'different signed tagged inputs')
    defs=(inputs/'definitions').read_bytes()
    require(json.loads(cert)['definitions']==digest('definitions',defs) and
            defs==(archive/'block/MakotoPkg/Defs.lean').read_bytes(), 'different signed package definitions')
    for receipt, path in [(span,writer),(strings,reader)]:
        for name, expected in receipt['modules'].items():
            require(sha((path/(name+'.lean')).read_bytes())==expected, 'changed verified callee module '+name)
    fixed=strings['fixed_width_proof']
    require(sha((reader/'fixed/PrefixImage.lean').read_bytes())==fixed['source'], 'changed fixed prefix module')
    replay_assertion(reader/'fixed',fixed['cnf'],fixed['lrat'])
    funcs={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']=='payload'}
    entries=image.core_entries(core)
    for key,row in [('put_span',span),('get_prefix',strings['entries']['get_prefix'])]:
        start,code=entries[funcs[key]]
        require(row['machine_sha256']==sha(code) and row.get('start',row.get('address'))==start,
                'wrong tagged callee '+key)
    paths=[stage,reader,reader/'fixed',writer,archive,archive/'full-word',PIN/'.lake/build/lib/lean',
           archive/'block',archive/'block/words']
    for report,directory in dependencies:
        check_archive(report,directory,paths)
    package = HERE/'tagged_paths'
    changed = list(core['fns'])
    for name, mode in [('read_option','reader'), ('write_option','writer')]:
        i = funcs[name]
        clauses = run_checker('release/tagged_paths', [mode], [encoded(changed[i]['ensures'])])
        changed[i] = dict(changed[i], ensures=json.loads(clauses))
    request = dict(get=entries[funcs['get_prefix']][0], put=entries[funcs['put_span']][0],
                   template=(HERE/'tagged_rows.lean.inc').read_text(),
                   control=(package/'control.lean.inc').read_text(),
                   alternate=signed_clauses(dict(core, fns=changed), 'tagged'))
    for name in ('get_tagged','read_option','read_result','put_tagged','write_option','write_result'):
        address, body = entries[funcs[name]]
        request[name] = dict(pc=address, code=words(body))
    rows, control, metadata, controls = json.loads(
        run_checker('release/tagged_paths', ['rows'], [encoded(request)]))
    modules={}
    def compile(name,source_text):
        modules[name] = compile_module(stage,name,source_text,paths)
    compile('TaggedSigned',signed_clauses(core, 'tagged'))
    compile('TaggedRows', rows)
    for module,file in [('TaggedReader','tagged_reader'),('TaggedWriter','tagged_writer'),
                        ('TaggedReadBytes','tagged_read_bytes'),('TaggedWriteBytes','tagged_write_bytes')]:
        compile(module,(HERE/(file+'.lean.inc')).read_text())
    compile('TaggedControl', control)
    compile('TaggedAudit', (package/'audit.lean.inc').read_text())
    for report,directory in dependencies:
        check_archive(report,directory,paths)
    compiled=objects(stage,paths)
    stale=stale_archive_control(stage,paths)
    require([sha(path.read_bytes()) for path in receipts]==fingerprints,'tagged input receipt changed')
    return dict(compiled_modules=compiled,stale_module_control=stale,proof_directory=stage.name,signed=source,image_sha256=sha(image.data),core_sha256=sha(raw),
                entries=metadata,modules=modules,native_mutations=controls,
                read_rows=metadata['get_tagged']['normalized_rows'],
                write_rows=metadata['write_option']['normalized_rows'],
                source_mutations=['read_option tag bound','write_option absent tag byte'],
                validator_receipt_sha256=fingerprints[0],span_receipt_sha256=fingerprints[1],prefix_receipt_sha256=fingerprints[2],
                source_theorems=['TaggedReadBytes.verified','TaggedReader.publicResults','TaggedWriteBytes.verified'],
                scope='All layouts, source-valid disjoint slices and return storage on Darwin ARM64. Byte projections separate stack scratch and assume returning memcpy.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('public',type=Path,help='verified utf8-result.json or its directory for --utf8-callers')
    parser.add_argument('span',type=Path,nargs='?',help='verified span-writer.json unless using --utf8-callers')
    parser.add_argument('out',type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--readers', action='store_true', help='check get_span, read_field and read_bytes')
    modes.add_argument('--lengths', action='store_true', help='check read_length and read_count')
    modes.add_argument('--tagged', type=Path, metavar='STRINGS', help='check Option and Result operations against string-results.json')
    modes.add_argument('--utf8-callers', action='store_true', help='check the two UTF-8 callers using only the validator archive')
    args = parser.parse_args()
    if args.utf8_callers != (args.span is None):
        parser.error('supply a span-writer receipt for every mode except --utf8-callers')
    args.out.mkdir(parents=True,exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    if args.utf8_callers:
        public, archive = archived(args.public/'utf8-result.json')
        result = run_utf8_callers(public, archive, stage)
        filename = 'utf8-callers.json'
    elif args.tagged:
        result = run_tagged(args.public, args.span, args.tagged, stage)
        filename = 'tagged-results.json'
    elif args.readers or args.lengths:
        result = run_readers(args.public, args.span, stage, lengths=args.lengths)
        filename = 'length-readers.json' if args.lengths else 'span-readers.json'
    else:
        result = run(args.public, args.span, stage)
        filename = 'string-results.json'
    write_json(stage/filename, result)
    write_json(args.out/filename, result)
    if args.tagged:
        print(len(result['entries']), sum(row['instruction_words'] for row in result['entries'].values()),
              len(result['native_mutations']))
    elif args.lengths:
        print('Verified length and count readers with', len(result['native_mutations']), 'machine controls')
    elif args.readers:
        print('Verified signed get_span, read_field and read_bytes')
    elif not args.utf8_callers:
        print('Verified signed payload string results for', ', '.join(result['entries']))
