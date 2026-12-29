"""Replay the Makoto release edits against the original independent evaluators."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from core_binding import encoded, run_checker, release_lean
from macho import Image, PIN, linkage, require
from norito import sha, write_json
from release.acyclic_progress import compile_module


CASES = (HERE / 'cases.json').read_bytes()
SUITES = {name: rows for name, rows in json.loads(CASES).items() if name not in ('checksum', 'forward')}


def native(mode, facts, *, image=None):
    inputs = [CASES, encoded(facts)]
    if image is not None:
        inputs.append(image.data)
    return run_checker('release/controls', [mode], inputs)


def context(group, image, core, entries):
    text = image.text
    facts = dict(group=group, text=[text.offset, text.addr, text.size], entries={
        f"{fn['name']['module']}::{fn['name']['name']}": [i, entries[i][0], len(entries[i][1])]
        for i, fn in enumerate(core['fns']) if i in entries
    })
    if group == 'memory':
        facts['imports'] = {}
        for addr, symbol in linkage(image)[0].items():
            facts['imports'].setdefault(symbol, addr)
    return facts


def controls(group, image, core, tmp):
    entries = image.core_entries(core)
    facts = context(group, image, core, entries)
    for i, case in enumerate(SUITES[group]):
        header, data = native('edit', dict(facts, index=i), image=image).split(b'\n', 1)
        site = json.loads(header)
        file = tmp/'changed.dylib'
        file.write_bytes(data)
        mutant = Image(file)
        fid = site['fid']
        addr, original = entries[fid]
        yield case, site, mutant, addr, original, mutant._function_bytes(addr)


def check_witnesses(group, image, core, edits, out, core_data):
    from core_verify import equivalence
    from release.header_writer import primitive_projection
    from release.link_slot_memory import scalar_obligation

    pairs, reports = [], {}
    for case, site, _, addr, original, altered in edits:
        fid = site['fid']
        name = case['caller'].split('::')[1]
        if group == 'progress':
            for label, changed, bound, expected in case['tests']:
                source, _ = scalar_obligation(image, core, fid, addr, altered if changed else original,
                                       bound=bound, witness=(case['values'], expected))
                release_lean(out/label, 'ProgressWitness', source)
            print('Two-byte store accepted on the original and rejected on the one-instruction budget and self-branch')
        elif group == 'frame':
            pairs.append([primitive_projection(image, core, core['fns'][fid], addr, body, label+'_'+name)
                          for body, label in ((original, 'original'), (altered, 'changed'))])
            reports[name] = dict(pc=site['pc'], original=site['before'], replacement=site['after'],
                                 arguments=case['arguments'])
        else:
            sides = []
            for body in (original, altered):
                terms, claim, _ = equivalence(core, fid, body, addr, image)
                require(terms.memory and not terms.extra_memories, 'unexpected mutation memory model')
                sides.append(dict(binders=terms.binders(), claim=claim.name, vars=list(terms.vars.items()),
                                  lines=[[term.name, expr] for term, expr in terms.lines]))
            source = native('scalar', dict(group=group, index=site['index'], sides=sides)).decode()
            release_lean(out, 'ScalarWitness'+str(fid), source)
            print(f'Rejected {name} mutation', flush=True)
    if group == 'frame':
        source = native('frame', dict(group=group, pairs=pairs)).decode()
        proof = compile_module(out, 'FramePrimitiveMutations', source, [out, PIN/'.lake/build/lib/lean'])
        result = dict(image_sha256=sha(image.data), core_sha256=sha(core_data), controls=reports, proof_sha256=proof)
        write_json(out/'mutations.json', result)
        print(result)


def container(image, core, caller, addr, data):
    from release import link_slot_memory, normal_effects
    from release import span_writer_result, string_results
    from utf8 import Routine

    r = Routine(addr, data)
    if caller == 'payload::put_prefix':
        span_writer_result.prefix_paths('control', r.words)
    elif caller == 'payload::get_prefix':
        string_results.prefix_decoder(data)
    elif caller in ('collections::next_entry', 'payload::get_tagged'):
        targets = {normal_effects.qualified(core['fns'][i]): pc
                   for i, (pc, _) in image.core_entries(core).items()}
        normal_effects.reader_cases(caller.split('::')[1], addr, data, targets['payload::get_prefix'],
                                    targets['simdutf8::valid_utf8'], control=True)
    elif caller == 'payload::read_array':
        link_slot_memory.array_plan(r, 'read')
    elif caller == 'payload::write_array':
        link_slot_memory.array_plan(r, 'write')
    elif caller == 'text::write':
        span_writer_result.copy_tail(r, True, linkage(image)[0])
    else:
        raise RuntimeError('unknown container lift')


def memory(image, core, mutant, caller, fid, out):
    from release import link_slot_memory, sha_stream_bounds, span_writer_result
    from utf8 import Routine

    imports, _ = linkage(image)
    entry = mutant.core_entries(core)[fid]
    r = Routine(*entry)
    if caller == 'payload::finish_field':
        link_slot_memory.field_lemmas(r, imports)
    elif caller == 'payload::copy_bytes':
        link_slot_memory.copy_trace(entry[1], r.base, imports, True, True)
    elif caller == 'payload::put_span':
        span_writer_result.copy_tail(r, False, imports)
    elif caller == 'text::write':
        goal = link_slot_memory.bulk_path(r, True, True, 0x224)
        module = out/'IncorrectMemoryDomain.lean'
        module.write_text((HERE.parent/'memory_domains.lean.inc').read_text()+'\n'+goal+'\n')
        proc = subprocess.run(['lean', module], cwd=PIN, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        if proc.returncode != 0:
            raise ValueError(proc.stdout)
    elif caller == 'sha2::clear_tail':
        run_checker("release/copy_paths", ["clear"], [encoded([64, 32]), entry[1]])
    elif caller == 'sha512::finalize':
        idx, = (i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'sha512', 'name': 'compress'})
        compressor = image.core_entries(core)[idx][0]
        rows = sha_stream_bounds.padding_calls(mutant, imports, entry, compressor, 128)
        run_checker("release/copy_paths", ["finalize"], [encoded([128, entry[0]+0xd8, rows])])
    else:
        raise RuntimeError('unknown memory lift')


def check_domains(group, image, core, edits, out):
    results = []
    for case, site, mutant, addr, original, altered in edits:
        caller = case['caller']
        if group == 'container':
            container(image, core, caller, addr, original)
        error = None
        try:
            if group == 'container':
                container(image, core, caller, addr, altered)
            elif group == 'memory':
                memory(image, core, mutant, caller, site['fid'], out)
        except (ValueError, KeyError, TypeError) as exc:
            if group != 'container' and not isinstance(exc, ValueError):
                raise
            error = str(exc)
        results.append(dict(site, error=error))
    report = json.loads(native('judge', dict(group=group, results=results)))
    print('Rejected ' + ', '.join(report) if group == 'container' else json.dumps(report, indent=2))


def main():
    parser = argparse.ArgumentParser(prog='controls.sh', description=__doc__)
    modes = parser.add_subparsers(dest='group', required=True)
    for name in SUITES:
        sub = modes.add_parser(name)
        for key in ('image', 'core'):
            if name == 'scalar':
                sub.add_argument('--'+key, type=Path, required=True)
            else:
                sub.add_argument(key, type=Path)
        if name in ('frame', 'progress'):
            sub.add_argument('out', type=Path)
    args = parser.parse_args()
    image = Image(args.image)
    core_data = args.core.read_bytes()
    core = json.loads(core_data)
    with tempfile.TemporaryDirectory(prefix='release-controls-') as work:
        tmp = Path(work)
        out = args.out.resolve() if hasattr(args, 'out') else tmp
        out.mkdir(parents=True, exist_ok=True)
        edits = controls(args.group, image, core, tmp)
        if args.group in ('progress', 'frame', 'scalar'):
            check_witnesses(args.group, image, core, edits, out, core_data)
        else:
            check_domains(args.group, image, core, edits, out)


if __name__ == '__main__':
    main()
