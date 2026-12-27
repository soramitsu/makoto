"""Check the linked string reader and writer against all their signed Option result clauses."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_lrat import replay
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release import prefix_flow, prefix_image, utf8_callers
from release.acyclic_progress import compile_module
from release.composition_source import bind_source, signed_clauses
from release.header_writer import sat_module
from release.normal_effects import proof_directory
from release.utf8_result import audited
from span_calls import bind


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


def run(public_file, span_file, stage):
    from release.module_identity import check_archive, objects, stale_archive_control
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
    rows, callers = utf8_callers.lift(image,core)
    require(callers['targets']['get'] == start and callers['targets']['put'] == span_start, 'wrong caller targets')
    fixed, action, checked = prefix_image.lift(start,body)
    rejected = prefix_image.controls(start,body)
    template = (HERE/'prefix_flow.lean.inc').read_text()
    flow, coverage = prefix_flow.generate(body,checked,template)
    rejected += prefix_flow.controls(body,checked,template)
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
    compile('Utf8Callers', (HERE/'utf8_callers.lean.inc').read_text().replace('READ_ROWS',str(rows['read_string']))
            .replace('WRITE_ROWS',str(rows['write_string'])))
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


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('public',type=Path,help='verified utf8-result.json')
    parser.add_argument('span',type=Path,help='verified span-writer.json')
    parser.add_argument('out',type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    result = run(args.public,args.span,stage)
    write_json(stage/'string-results.json',result)
    write_json(args.out/'string-results.json',result)
    print('Verified signed payload string results for', ', '.join(result['entries']))
