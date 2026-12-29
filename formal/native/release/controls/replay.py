"""Replay the Makoto release edits against the original independent evaluators."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from core_binding import encoded, run_checker
from macho import Image, PIN, linkage, require
from norito import sha, write_json
from release import checksum_domains as checksum
from release.acyclic_progress import compile_module


CASES = (HERE / 'cases.json').read_bytes()
SUITES = json.loads(CASES)
WORDS = (HERE / 'word_cases.json').read_bytes()
WORD_SUITES = json.loads(WORDS)


def native(mode, facts, *, data=CASES, image=None):
    inputs = [data, encoded(facts)]
    if image is not None:
        inputs.append(image.data)
    return run_checker('release/controls', [mode], inputs)


def context(group, image, core, entries):
    text = image.text
    facts = dict(group=group, text=[text.offset, text.addr, text.size], entries={
        f"{fn['name']['module']}::{fn['name']['name']}": [i, entries[i][0], len(entries[i][1])]
        for i, fn in enumerate(core['fns']) if i in entries
    })
    if group == 'forward':
        from release.normal_effects import writer_domains
        sites, _ = writer_domains(image, core)
        facts['sites'] = [[r['caller'], r['callee'], r['pc']] for r in sites]
    elif group == 'checksum':
        facts['transfers'] = {'frame::'+k: v for k, v in checksum.inventory(image, core).items()}
    elif group == 'memory':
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


def check_crc(image, core, out):
    if core is None:
        start, raw = image.symbol('_mk_fn70')
    else:
        fid, = (i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'frame', 'name': 'crc64_xz'})
        start, raw = image.core_entries(core)[fid]
    target, _ = image.symbol('_mk_crc64_xz_copy')
    source = native('crc', [start, target], data=raw).decode()
    checksum.lean(out, 'CrcSpan', (HERE.parent/'CrcSpan.lean').read_text())
    checksum.lean(out, 'Mutations', source)
    print('Rejected changes to ' + ', '.join(line.split()[1] for line in source.splitlines()
                                              if line.startswith('theorem ') and 'code.set!' in line))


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
                checksum.lean(out/label, 'ProgressWitness', source)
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
            checksum.lean(out, 'ScalarWitness'+str(fid), source)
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


def checksum_call(image, core, mutant, case, fid):
    from core_expr import Terms
    from release.frame_seal_progress import Caller

    name = case['caller'].split('::')[1]
    if name == 'crc64_xz':
        checksum.inventory(mutant, core)
    elif name == 'checksum_and_alignment':
        private = case['site'] == 'first'
        entries = (image if private else mutant).core_entries(core)
        funcs = {addr: core['fns'][i]['name']['name'] for i, (addr, _) in entries.items()
                 if core['fns'][i]['name']['module'] == 'frame'}
        funcs[mutant.address(checksum.HELPER)] = 'crc'
        state = (Caller if private else checksum.Closed)(mutant, funcs)
        state.observed = {}
        state.check(f'_mk_fn{fid}' if private else mutant.function(entries[fid][0])[0])
    else:
        reader = name == 'open_frame'
        mod = checksum.frame_read if reader else checksum.frame_write
        syms, ids = mod.bind(mutant, core)
        state = (checksum.Reader if reader else checksum.Writer)(mutant, ids, Terms(), name, mod.Sample())
        state.observed, state.copy = set(), name == 'write_frame'
        state.result(syms[name])


def check_domains(group, image, core, edits, out):
    from release.normal_effects import writer_domains
    results = []
    for case, site, mutant, addr, original, altered in edits:
        caller = case['caller']
        if group == 'container':
            container(image, core, caller, addr, original)
        error = None
        try:
            if group == 'container':
                container(image, core, caller, addr, altered)
            elif group == 'forward':
                writer_domains(mutant, core)
            elif group == 'memory':
                memory(image, core, mutant, caller, site['fid'], out)
            elif group == 'checksum':
                checksum_call(image, core, mutant, case, site['fid'])
        except (ValueError, KeyError, TypeError) as exc:
            if group != 'container' and not isinstance(exc, ValueError):
                raise
            error = str(exc)
        results.append(dict(site, error=error))
    report = json.loads(native('judge', dict(group=group, results=results)))
    print('Rejected ' + ', '.join(report) if group == 'container' else json.dumps(report, indent=2))


def setup_words(group, image, core, release):
    """Bind original targets once, then observe each separately edited image."""
    if group == 'crc16':
        from crc16 import VerificationError, run
        run(image, core, release=release)

        def observe_crc(mutant, idx, tmp):
            try:
                run(mutant, core, release=release)
            except VerificationError as exc:
                return str(exc)
            return None

        return observe_crc

    if group == 'utf8':
        from utf8 import VerificationError, run
        run(image, core, release=release)

        def observe_utf8(mutant, idx, tmp):
            try:
                run(mutant, core, release=release)
            except (VerificationError, KeyError) as exc:
                return str(exc)
            return None

        return observe_utf8

    from utf8 import Routine
    if group == 'length_write':
        from native_suite import bind_writer, width_partition_lemmas, writer_proof
        ids = bind_writer(core)
        widths = encoded(width_partition_lemmas())
    else:
        ids = {(f['name']['module'], f['name']['name']): i for i, f in enumerate(core['fns'])}
    entries = image.core_entries(core)

    def address(module, name):
        return entries[ids[module, name]][0]

    if group == 'length_read':
        from native_suite import prefix_check
        decoder = address('payload', 'get_prefix')
        fixed = address('payload', 'read_word')

        def observe_reader(mutant, idx, tmp):
            changed = mutant.core_entries(core)
            try:
                prefix_check("--decode", Routine(*changed[ids['payload', 'get_prefix']]), fixed)
                prefix_check("--dense", Routine(*changed[ids['payload', 'read_count']]), decoder)
            except (ValueError, KeyError) as exc:
                return str(exc)
            return None

        return observe_reader

    if group == 'length_write':
        prefix = address('payload', 'put_prefix')

        def observe_writer(mutant, idx, tmp):
            changed = mutant.core_entries(core)
            def check(module, name, mode):
                r = Routine(*changed[ids[module, name]])
                data = dict(base=r.base, code=r.words, target=prefix, copy=address('text', 'copy'),
                            label='boundary' if idx == 18 else 'mut')
                inputs = [encoded(data)] + ([widths] if mode == 'trace' else [])
                return json.loads(run_checker('length_write', [mode], inputs))

            if idx == 18:
                # Equality is absent from the sampled traces. Require the
                # traces to pass and Lean to reject the universal bound.
                _, lemmas = check('payload', 'put_prefix', 'trace')
                path = tmp / 'lean-rejection.log'
                try:
                    with path.open('w') as log:
                        writer_proof(lemmas, tmp / 'proof', log)
                except subprocess.CalledProcessError:
                    message = path.read_text()
                    if 'omega could not prove' not in message:
                        raise AssertionError('expected universal arithmetic counterexample: ' + message[:800])
                    return 'omega could not prove'
                return None
            try:
                check('payload', 'put_prefix', 'trace')
                check('payload', 'write_length', 'wrapper')
                check('text', 'write', 'text')
            except (ValueError, KeyError) as exc:
                return str(exc)
            return None

        return observe_writer

    if group == 'text_object':
        from macho import linkage
        from native_suite import text_assignment, text_layout

        def observe_text(mutant, idx, tmp):
            changed = mutant.core_entries(core)
            imports, probes = linkage(mutant)
            try:
                text_layout(Routine(*changed[ids['text', 'empty']]), mutant, imports, probes)
                routine = Routine(*changed[ids['text', 'assign']])
                valid = address('simdutf8', 'valid_utf8')
                if release:
                    text_assignment(routine, valid, imports=imports)
                else:
                    text_assignment(routine, valid, copy=address('text', 'copy'))
            except ValueError as exc:
                return str(exc)
            return None

        return observe_text

    raise ValueError('unknown word control group: ' + group)


def word_edits(key, image, core):
    entries = image.core_entries(core)
    facts = context(key, image, core, entries)
    if key in ('crc16', 'crc16-release'):
        # The constant table lives outside the instruction section.
        base = image.address('_mk_ccitt_table')
        image.read(base, 512)
        segment = image._segment_named('__TEXT')
        facts['table'] = [segment[3] + base - segment[1], base, 512]
        facts['entries']['_mk_ccitt_table'] = [len(core['fns']), base, 512]
    for i, case in enumerate(WORD_SUITES[key]):
        packet = native('edit', dict(facts, index=i), data=WORDS, image=image)
        header, data = packet.split(b'\n', 1)
        yield case, json.loads(header), data


def check_words(group, image, core, *, release=False):
    key = group + ('-release' if release else '')
    observe = setup_words(group, image, core, release)
    with tempfile.TemporaryDirectory(prefix='word-controls-') as work:
        tmp = Path(work)
        # Stale lifts must never turn a change to an unrelated word into a
        # passing negative control. UTF-8 and CRC check the original in setup.
        if group not in ('utf8', 'crc16'):
            mismatch = observe(image, -1, tmp)
            require(mismatch is None, f'{group}: original image rejected: {mismatch}')
        results = []
        target = tmp/'changed.dylib'
        for case, site, data in word_edits(key, image, core):
            target.write_bytes(data)
            error = observe(Image(target), site['index'], tmp)
            results.append(dict(site, error=error))
        report = native('word-report', dict(group=key, results=results), data=WORDS)
        print(report.decode(), end='')
    return len(results)


def main():
    parser = argparse.ArgumentParser(prog='controls.sh', description=__doc__)
    modes = parser.add_subparsers(dest='group', required=True)
    groups = [name for name in WORD_SUITES if not name.endswith('-release')]
    for name in ('crc', *SUITES, *groups):
        sub = modes.add_parser(name)
        for key in ('image', 'core'):
            if name == 'scalar':
                sub.add_argument('--'+key, type=Path, required=True)
            elif name == 'crc' and key == 'core':
                sub.add_argument('--core', type=Path)
            else:
                sub.add_argument(key, type=Path)
        if name + '-release' in WORD_SUITES:
            sub.add_argument('--release', action='store_true')
        if name in ('frame', 'progress'):
            sub.add_argument('out', type=Path)
    args = parser.parse_args()
    image = Image(args.image)
    core_data = args.core.read_bytes() if args.core else None
    core = json.loads(core_data) if core_data else None
    if args.group in groups:
        count = check_words(args.group, image, core, release=getattr(args, 'release', False))
        print(f'{count} mutations rejected.')
        return
    with tempfile.TemporaryDirectory(prefix='release-controls-') as work:
        tmp = Path(work)
        out = args.out.resolve() if hasattr(args, 'out') else tmp
        out.mkdir(parents=True, exist_ok=True)
        if args.group == 'crc':
            check_crc(image, core, out)
            return
        edits = controls(args.group, image, core, tmp)
        if args.group in ('progress', 'frame', 'scalar'):
            check_witnesses(args.group, image, core, edits, out, core_data)
        else:
            check_domains(args.group, image, core, edits, out)


if __name__ == '__main__':
    main()
