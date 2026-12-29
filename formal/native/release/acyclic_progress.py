"""Compose linked readers, collections and writers with their verified terminating callees."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, replay as check_lrat, run_checker
from macho import Image, PIN, linkage, require, words
from norito import sha, write_json

CALLERS = {
    'collections::open_sequence', 'collections::open_map', 'collections::open_entries',
    'collections::next_element', 'collections::next_entry',
    'collections::empty_and_multi_element_sequences', 'collections::map_entry_boundaries',
    'payload::read_length', 'payload::read_count', 'payload::read_field', 'payload::read_bytes',
    'payload::read_option', 'payload::read_result', 'payload::get_span', 'payload::get_tagged',
    'payload::read_string', 'payload::valid_utf8', 'simdutf8::invalid_span_and_empty_span',
}
PREFIX = 'payload::get_prefix'
UTF = 'simdutf8::valid_utf8'
BULK = ('payload::put_span', 'text::write')
WRITERS = {f'{ns}::write_{kind}' for ns in ('encoder','payload')
           for kind in ('field','bytes','option','result','string')} | {'encoder::write_text','payload::put_tagged'}
GUARDED = {'payload::byte_and_string_payloads', 'payload::option_result_and_field_boundaries',
           'payload::backpatch_nested_derived_fields', 'simdutf8::utf8_cross_word_and_bounded_tail'}


def lean_module(out, name, source, *, single_job=False):
    path = out / (name + ".lean")
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(out))
    jobs = ["-j1"] if single_job else []
    subprocess.run(["lean", *jobs, "-DwarningAsError=true", "-R", out, "-o", path.with_suffix(".olean"), path],
                   check=True, cwd=PIN, env=env)
    subprocess.run(["leanchecker", name], check=True, cwd=PIN, env=env)


def successor_graph(image, start, raw):
    """Marshal the independent instruction observer in routine-sized batches."""
    view = dict(linked_environment(image), start=start)
    rows = run_checker('release/progress_audit', ['edges'], [encoded(view), raw])
    return [(kind, tuple(targets)) for kind, targets in json.loads(rows)]


def progress_sources():
    from native_suite import checker_sources

    files = [Path(__file__), HERE/'control_bounds.sh', HERE/'ControlBounds.lean.inc', HERE.parent/'Flow.lean',
             HERE.parent/'flow.sh', HERE.parent/'macho.py', HERE.parent/'core_binding.py',
             *checker_sources(HERE.parent/'image')]
    sources = {p.name: sha(p.read_bytes()) for p in files}
    sources.update({str(p.relative_to(HERE.parent)): sha(p.read_bytes()) for p in checker_sources(HERE.parent/'linked_flow')})
    for name in ('progress_goals', 'progress_audit'):
        sources.update({str(p.relative_to(HERE)): sha(p.read_bytes()) for p in checker_sources(HERE/name)})
    sources['progress_goals/Bounds.lean.inc'] = sha((HERE/'progress_goals/Bounds.lean.inc').read_bytes())
    return encoded(sources)


def execution_bounds(image, core, out, replay=None, *, mode='bounds'):
    """Run the Makoto-selected modules with Lean and supply the checked bytes to the receipt reader."""
    audit = 'release/progress_audit'
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    before = progress_sources() if mode == 'bounds' else None
    imports, probes = linkage(image)
    section = image.text
    facts = dict(image.entry_metadata(core), functions=image._functions, symbols=image.instruction_symbols(),
                 text=[section.addr, section.offset, section.size], imports=sorted(imports.items()), probes=sorted(probes))
    if mode == 'empty':
        from native_suite import text_layout
        from utf8 import Routine
        index, = (i for i, f in enumerate(facts['fns']) if f == {'module': 'text', 'name': 'empty'})
        layout = text_layout(Routine(*image.core_entries(core)[index]), image, imports, probes)
        facts['times'] = layout['times']
    observation = encoded(facts)
    header, body = run_checker(audit, [mode], [observation, image.data]).split(b'\n', 1)
    plan = json.loads(header)
    metadata = encoded(plan['data'])
    for module, path in plan['models']:
        lean_module(out, module, (HERE/path).read_text())
    checked = []
    for module, job, model in plan['jobs']:
        template = (HERE/model).read_bytes()
        if job == 'bulk':
            cut = plan['cut']
            payload = run_checker('release/bulk_paths', [], [metadata, body[:cut], body[cut:], template])
        else:
            payload = run_checker('release/progress_goals', [job], [metadata, body, template, image.data])
        report, source = payload.split(b'\n', 1)
        lean_module(out, module, source.decode(), single_job=job == 'widths')
        require((out/(module+'.lean')).read_bytes() == source, 'progress obligation changed')
        checked.extend([report, source])
    if mode == 'bounds':
        inputs = [observation, image.data, json.dumps(core, sort_keys=True).encode(), before, progress_sources(), *checked]
        if replay is not None:
            inputs.append(replay.read_bytes())
        receipt = run_checker(audit, ['replay' if replay is not None else 'report'], inputs)
    else:
        receipt = run_checker(audit, ['width-proof' if mode == 'widths' else 'proof'], [image.data, *checked])
    result = json.loads(receipt)
    if mode == 'widths':
        (out/'progress.json').write_text(json.dumps(result, indent=2) + '\n')
    else:
        write_json(out/('bounds.json' if mode == 'bounds' else mode+'-progress.json'), result)
    return result


def scan_claims(image, start, body, loans, **details):
    """Observe every successor for one byte scan and request its two Lean modules."""
    transfers = successor_graph(image, start, body)
    data = dict(start=start,graph=transfers,**details)
    pkg = HERE/'parse_paths'
    if details.get('mode') == 'frame':
        args, progress, model = 'FrameArguments', 'Frame', 'frame_open_progress'
    else:
        args, progress, model = 'Arguments', 'Progress', 'literal_parse_progress'
    templates = [HERE.parent/'core_axioms.lean.inc',pkg/(args+'.lean.inc'),HERE/'scan_bytes.lean.inc',
                 HERE/(model+'.lean.inc'),pkg/(progress+'.lean.inc')]
    return json.loads(run_checker('release/parse_paths', [], [encoded(data),body,loans.encode()],trailing=templates))


def routines_by_name(image, core):
    routines = {}
    for fid, (pc, body) in image.core_entries(core).items():
        fn = core['fns'][fid]['name']
        name = fn['module'] + '::' + fn['name']
        require(name not in routines, 'duplicate Core function')
        routines[name] = pc, body
    return routines


def linked_environment(image):
    imports, probes = linkage(image)
    return dict(imports=sorted(imports), starts=sorted(image.starts), probes=sorted(probes),
                stops=sorted(k for k, v in imports.items() if v in ("_exit", "___stack_chk_fail")))


def compile_module(folder, name, source, path):
    f = folder / (name + '.lean')
    f.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in path))
    proc = subprocess.run(['lean','-j1','-DwarningAsError=true','-R',str(folder),'-o',str(f.with_suffix('.olean')),str(f)],
                          cwd=PIN,env=env,capture_output=True,text=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    (folder/(name+'-axioms.log')).write_text(proc.stdout)
    require('sorryAx' not in proc.stdout and 'Lean.ofReduceBool' not in proc.stdout, 'unexpected native/sorry axiom')
    subprocess.run(['leanchecker',name], cwd=PIN,env=env,check=True)
    return sha(f.read_bytes())


def get_report(dir_, filename, checksum):
    obj = json.loads((dir_/filename).read_bytes())
    require(obj['image_sha256'] == checksum, f'{filename} checked a different linked candidate')
    return obj


def guarded_sources(routines, guards, normal, trap, entries, source):
    """Supply the original theorem bytes and the linked body containing each cookie check."""
    rows, bodies = [], bytearray()
    for desc in guards:
        name, model = desc['name'], desc['model']
        require(model.isidentifier(), 'invalid guard model name')
        base, body = routines[name]
        raw = (normal / (model + '.lean')).read_bytes()
        rows.append(dict(desc, base=base, size=len(body), source=raw.decode()))
        bodies.extend(body)
    observed = dict(guards=rows, entries=entries, trap=trap)
    templates = [HERE / 'writer_progress.lean.inc', HERE / 'writer_progress_guards.lean.inc']
    templates.extend(HERE / 'writer_branches' / (part + '.lean.inc') for part in ('Extra','Joined','Normal','Return'))
    packet = run_checker('release/writer_branches', [], [encoded(observed), bodies, source.encode()], trailing=templates)
    linked, ranked, joined, checks, theorems = json.loads(packet)
    names = dict(theorems)
    require(set(names) == {e['start'] for e in entries}, 'missing guarded return theorem')
    for entry in entries:
        entry['theorem'] = names[entry['start']]
    return linked, ranked, joined, checks


def writers(image, core, out, *, bulk, utf8, vector, scalar, control, acyclic, normal=None, reload=None, unit=None):
    paths = [Path(p).resolve() for p in (out, bulk, utf8, vector, scalar, control, acyclic)]
    out, bulk, utf8, _, _, _, acyclic = paths
    out.mkdir(parents=True, exist_ok=True)
    digest = sha(image.data)
    limits = get_report(bulk, 'bulk-progress.json', digest)['entries']
    utf = get_report(utf8, 'utf8-complete.json', digest)
    get_report(acyclic, 'acyclic-progress.json', digest)
    routines = routines_by_name(image, core)
    require(limits.keys() == set(BULK), 'unexpected bulk theorem inventory')
    require(utf['name'] == UTF and utf['start'] == routines[UTF][0], 'different UTF validator')
    targets = [(routines[n][0], limits[n]['pc'], limits[n]['instruction_bound_including_ret']) for n in BULK]
    guards = []
    if normal is not None:
        paths.extend(Path(p).resolve() for p in (normal, reload, unit))
        normals = get_report(paths[-3], 'normal-guards.json', digest)
        guards = [r for r in normals['entries'] if r['name'] in GUARDED]
        require(len(guards) == len(GUARDED) and {r['name'] for r in guards} == GUARDED, 'missing guarded entry')
    callers = GUARDED if guards else WRITERS
    names = sorted(callers, key=lambda name: routines[name][0])
    entries = [(routines[n][0], len(routines[n][1]), n) for n in names]
    body = b''.join(routines[n][1] for n in names)
    imports, probes = linkage(image)
    observed = dict(starts=sorted(image.starts), imports=sorted(imports), probes=sorted(probes),
                    guards=sorted(r['next_pc']-4 for r in guards), entries=entries,
                    order=[names.index(n) for n in sorted(names)], bulk=targets, utf=utf['start'])
    model = (HERE / 'writer_ranks/Image.lean.inc').read_bytes()
    inputs = [encoded(observed), body, model, b'-- guard theorems' if guards else b'']
    source, entries, sites, count = json.loads(run_checker('release/writer_ranks', [], inputs))
    require([(r['name'], r['start']) for r in entries] == [(n, routines[n][0]) for n in sorted(names)],
            'wrong writer entry inventory')
    report = dict(image_sha256=digest, entries=entries, handoffs=sites)
    if guards:
        trap, = [p for p, symbol in imports.items() if symbol == '___stack_chk_fail']
        linked, ranked, joined, checks = guarded_sources(routines, guards, paths[-3], trap, entries, source)
        compile_module(out, 'WriterFixtureImage', linked, paths)
        compile_module(out, 'WriterFixtureRank', ranked, paths)
        proof = compile_module(out, 'WriterFixtures', joined, paths)
        report.update(words=count, guards=checks, proof_sha256=proof,
                      domain="normal handler return under each native guard theorem's stack layout, stable Darwin cookie, and concrete private-write trace; all other caller branches are arbitrary")
        write_json(out / 'writer-fixtures.json', report)
    else:
        image_sha = compile_module(out, 'WriterImage', source, paths)
        kernel_sha = compile_module(out, 'WriterComplete', (HERE / 'writer_progress.lean.inc').read_text(), paths)
        report.update(concrete_caller_words=count, image_module_sha256=image_sha, source_sha256=kernel_sha,
                      theorem='Norito.Release.WriterProgress.allWritersReturn',
                      domain='ordinary ARM64 and returning Darwin ABI on admitted caller and private memory; all register values and branch outcomes within the bulk progress contract',
                      units='linked instructions including callees and RET; bulk callee costs charge their certified upper bounds, while Darwin internals are outside the count')
        write_json(out / 'writer-progress.json', report)
    return report


def leaf_domains(image, core, out, *, readers, prefix, utf8, vector, scalar, bounds):
    """Bind the independent scalar lifting to the linked reader argument proofs."""
    from release.link_slot_memory import scalar_obligation

    out, readers, prefix, utf8, vector, scalar, bounds = (
        Path(p).resolve() for p in (out, readers, prefix, utf8, vector, scalar, bounds)
    )
    out.mkdir(exist_ok=True, parents=True)
    digest = sha(image.data)
    loans = get_report(readers, "domains.json", digest)
    utf = get_report(utf8, "utf8-complete.json", digest)
    functions, code = [], bytearray()
    entries = {}
    for fid, (pc, data) in image.core_entries(core).items():
        fn = core["fns"][fid]
        name = "::".join(fn["name"][k] for k in ("module", "name"))
        require(name not in entries, "duplicate Core function")
        entries[name] = (fid, pc, data)
        typed = name == "payload::get_span" and fn["locals"][fn["params"][3]["local"]]["ty"] == "Bool"
        functions.append((fid, pc, len(data), name, typed))
        code.extend(data)
    require(utf["name"] == UTF and utf["start"] == entries[UTF][1], "different UTF validator")
    text, info = scalar_obligation(image, core, *entries[PREFIX])
    require((prefix / "ScalarProgress.lean").read_bytes() == text.encode(), "different scalar proof")
    observed = dict(linked_environment(image),
                    functions=functions, sites=loans["sites"], excluded_fixture_sites=loans["excluded_fixture_sites"],
                    path_lengths=info["path_lengths"], instruction_bound_including_ret=info["instruction_bound_including_ret"])
    package = HERE / "reader_ranks"
    packet = run_checker("release/reader_ranks", ["domains"],
                         [encoded(observed), text.encode(), (package / "Prefix.lean.inc").read_bytes(), code],
                         trailing=[HERE / "acyclic_progress_domains.lean.inc", package / "Domain.lean.inc",
                                   HERE.parent / "core_axioms.lean.inc"])
    source, sites, utf_site, target, mutation_pc = json.loads(packet)
    require(target == utf["start"] and len(sites) == 18, "wrong reader handoff inventory")
    path = out / "AcyclicDomains.lean"
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, bounds, readers, prefix, utf8, vector, scalar])))
    build = subprocess.run(["lean", "-DwarningAsError=true", "-R", out, "-o", path.with_suffix(".olean"), path],
                           cwd=PIN, env=env, capture_output=True, text=True)
    (out / "axiom-audit.log").write_text(build.stdout + build.stderr)
    require(build.returncode == 0, build.stdout + build.stderr)
    check_lrat(prefix / "problem.cnf", prefix / "refutation.lrat")
    subprocess.run(["leanchecker", "AcyclicDomains"], cwd=PIN, env=env, check=True)
    report = dict(image_sha256=digest, proof_sha256=sha(path.read_bytes()), prefix_proof_sha256=sha(text.encode()),
                  prefix=info, prefix_refutation={
                      "dimacs_sha256": sha((prefix / "problem.cnf").read_bytes()),
                      "lrat_sha256": sha((prefix / "refutation.lrat").read_bytes()),
                      "method": "independent RUP replay of the sole permitted BV evaluation assertion"},
                  utf8_site=utf_site, utf8_target=target, prefix_sites=sites,
                  entry_assumption="typed Bool in W3 only for payload::get_span; ordinary readable/stack ABI loans",
                  mutation=dict(pc=mutation_pc, original=0x52800023, mutated=0x52800043, theorem="nonBooleanModeRejected"))
    write_json(out / "acyclic-domains.json", report)
    return report


def prepare(image, core, out, control, readers, fixtures):
    checksum = sha(image.data)
    read = get_report(readers, 'domains.json', checksum)
    fixture = get_report(fixtures, 'domains.json', checksum)
    controls = get_report(control, 'bounds.json', checksum)
    require(sha((control/'ControlBounds.lean').read_bytes()) == controls['verification_sources']['ControlBounds.lean.inc'],
            'wrong control decoder')
    routines = routines_by_name(image, core)
    names = sorted(CALLERS, key=lambda n: routines[n][0])
    functions = [(routines[n][0], len(routines[n][1]), n) for n in names]
    code = b''.join(routines[n][1] for n in names)
    # The wrapper has a dedicated proof in the UTF-8 module, separate
    # from the public reader and closed fixture loan inventories.
    wrapper = 'payload::valid_utf8'
    target = routines[UTF][0]
    sites = read['sites'] + fixture['sites'] + [
        dict(address=routines[wrapper][0]+24, caller=wrapper, callee=UTF, target=target,
             theorem='Norito.Release.Utf8Progress.payloadCallsValidator')
    ]
    observed = dict(linked_environment(image), functions=functions, sites=sites, public=len(read['sites']),
                    prefix=routines[PREFIX][0], utf=target, other=routines['payload::put_prefix'][0])
    packet = run_checker('release/reader_ranks', ['compose'], [encoded(observed), code],
                         trailing=[HERE / 'reader_ranks/Composed.lean.inc'])
    source, entries, calls, count, leaves, tail, nested = json.loads(packet)
    starts = {pc: name for pc, _, name in functions}
    domains = {row['address']: row for row in sites}
    require([p for p, n in entries] == list(starts) and len(domains) == len(sites), 'invalid reader inventory')
    compile_module(out, 'Acyclic', 'import ControlBounds\n'+(HERE/'acyclic_progress.lean.inc').read_text(), [out,control])
    compile_module(out, 'AcyclicImage', source, [out,control])
    return dict(entries=[dict(start=p, name=starts[p], instruction_budget=n) for p, n in entries],
                handoffs=[dict(domains[p], pc=p, transfer=kind) for p, kind in calls],
                concrete_caller_words=count, leaf_sites=leaves,
                mutations=dict(changed_tail_target=tail, underbudget=tail, self_loop=nested))


def prefix_control(image, core, out, control):
    """Check get_prefix independently of scalar SAT reflection."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    fid, = [i for i, fn in enumerate(core["fns"])
            if fn["name"] == {"module": "payload", "name": "get_prefix"}]
    base, data = image.core_entries(core)[fid]
    inputs = [encoded([base]), data, (HERE / "acyclic_progress_prefix.lean.inc").read_bytes(),
              image.data, (HERE / "progress_goals/prefix.lean.inc").read_bytes()]
    payload = run_checker("release/progress_goals", ["prefix"], inputs)
    header, source = payload.split(b"\n", 1)
    report = json.loads(header)
    require(report["start"] == base and report["code_sha256"] == sha(data)
            and report["image_sha256"] == sha(image.data) and report["source_sha256"] == sha(source),
            "prefix rank inputs changed")
    digest = compile_module(out, "PrefixControl", source.decode(), [out, Path(control).resolve()])
    require(digest == report["source_sha256"], "prefix rank source changed during replay")
    write_json(out / "prefix-control.json", report)
    return report


def run(image, core, out, control, readers, fixtures, domains, libraries):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    control, readers, fixtures, domains = map(lambda p: Path(p).resolve(), (control,readers,fixtures,domains))
    checksum = sha(image.data)
    domain_report = get_report(domains,'acyclic-domains.json',checksum)
    require(sha((domains/'AcyclicDomains.lean').read_bytes()) == domain_report['proof_sha256'], 'wrong callee domain proof')
    result = prepare(image,core,out,control,readers,fixtures)
    paths = list(dict.fromkeys([out,domains,control,readers,fixtures]+[Path(lib).resolve() for lib in libraries]))
    source = 'import AcyclicImage\nimport AcyclicDomains\n' + (HERE/'acyclic_progress_complete.lean.inc').read_text()
    complete = compile_module(out,'AcyclicComplete',source,paths)
    kernel_prefix = out/'prefix'
    prefix = prefix_control(image, core, kernel_prefix, control)
    kernel = compile_module(out,'AcyclicKernel','import AcyclicComplete\nimport PrefixControl\n'+
                            (HERE/'acyclic_progress_kernel.lean.inc').read_text(), [kernel_prefix,*paths])
    report = {'image_sha256':checksum,'core_sha256':sha(json.dumps(core,sort_keys=True).encode()),
              **result, 'domain_report_sha256':sha((domains/'acyclic-domains.json').read_bytes()),
              'source_sha256':kernel,'scalar_join_sha256':complete,'checked_module':'Norito.Release.Acyclic.allKernelReturns',
              'prefix_control':prefix,'native_register_lemma':'Norito.Release.Acyclic.reachedPrefixMode',
              'arguments':'Typed valid caller-owned memory, private stack and ordinary ARM64/Darwin returns. Caller conditionals can choose either successor. At actual prefix calls the reached W3 transfer implies the scalar mode precondition. The UTF leaf permits every u64 interval. The budget charges every internal call and every native return, with a conservative 19-word allowance for the UTF entry. External memcpy instructions inside Darwin are outside the instruction count.'}
    write_json(out/'acyclic-progress.json',report)
    return report


def progress_workers():
    """Only the existing proof workers in the local schedule can be selected."""
    from functools import partial
    from core_binding import literal_replay
    from native_suite import field_proof, return_stage
    from utf8 import release_proof as utf8_release
    import sha_test_entries
    from release import (acyclic_progress, checksum_domains, failure_flow, frame_seal_progress,
                         guard_package, header_contract, link_slot_memory, link_slot_memory_header,
                         sha_stream_bounds)
    from release.normal_effects import check_containers
    from release.composition import check_closed_calls, literal_fixtures, text_progress

    return {
        "acyclic_progress.execution_bounds": acyclic_progress.execution_bounds,
        "acyclic_progress.leaf_domains": acyclic_progress.leaf_domains,
        "acyclic_progress.run": acyclic_progress.run,
        "acyclic_progress.writers": acyclic_progress.writers,
        "check_closed_calls": check_closed_calls,
        "check_containers": check_containers,
        "checksum_domains.crc_progress": checksum_domains.crc_progress,
        "checksum_domains.prefix_progress": checksum_domains.prefix_progress,
        "failure_flow.guard_contracts": failure_flow.guard_contracts,
        "failure_flow.linked_guards": failure_flow.linked_guards,
        "failure_flow.run": failure_flow.run,
        "field_proof": field_proof,
        "frame_seal_progress.encoder_seal": frame_seal_progress.encoder_seal,
        "frame_seal_progress.fixtures": frame_seal_progress.fixtures,
        "frame_seal_progress.open_frame": frame_seal_progress.open_frame,
        "frame_seal_progress.run": frame_seal_progress.run,
        "guard_package.run": guard_package.run,
        "header_contract.linked_range": header_contract.linked_range,
        "link_slot_memory.array_progress": link_slot_memory.array_progress,
        "link_slot_memory.assign_progress": link_slot_memory.assign_progress,
        "link_slot_memory.copy_progress": link_slot_memory.copy_progress,
        "link_slot_memory.scalar_progress": link_slot_memory.scalar_progress,
        "link_slot_memory_header.progress": link_slot_memory_header.progress,
        "link_slot_memory_header.streaming": link_slot_memory_header.streaming,
        "literal_fixture_progress.run": literal_fixtures,
        "literal_format_progress.generate": partial(literal_replay, "format"),
        "literal_format_progress.parse": partial(literal_replay, "parse"),
        "return_stage": return_stage,
        "sha_stream_bounds.closed": sha_stream_bounds.closed,
        "sha_stream_bounds.digest": sha_stream_bounds.digest,
        "sha_stream_bounds.entries": sha_stream_bounds.entries,
        "sha_stream_bounds.finalize": sha_stream_bounds.finalize,
        "sha_stream_bounds.finalizer_domains": sha_stream_bounds.finalizer_domains,
        "sha_stream_bounds.fixtures": sha_stream_bounds.fixtures,
        "sha_stream_bounds.run": sha_stream_bounds.run,
        "sha_stream_bounds.wide": sha_stream_bounds.wide,
        "sha_test_entries.run": sha_test_entries.run,
        "text_fixture_progress.run": text_progress,
        "utf8_release": utf8_release,
    }


def progress_observations(work, stage, scalar_replay=None):
    """Run Makoto's ordered work list against the shared proof interpreters."""
    from concurrent.futures import ThreadPoolExecutor

    workers = progress_workers()
    imagefile, corefile = work / 'image', work / 'core'
    image, core = Image(imagefile), json.loads(corefile.read_bytes())
    if scalar_replay is not None:
        from release.link_slot_memory import scalar_entries
        for key, *_ in scalar_entries(image, core):
            require((scalar_replay / key.replace('::', '-') / 'ScalarProgress.lean').is_file(),
                    'missing scalar proof directory for ' + key)
    checked, observations = {}, {}
    values = dict(image=image, core=core, imagefile=imagefile, corefile=corefile, scalar_replay=scalar_replay,
                  checked=checked, utf8_exception={'simdutf8::valid_utf8'}, stage=stage)

    def argument(value):
        if isinstance(value, list):
            return [argument(item) for item in value]
        if not isinstance(value, str) or not value.startswith('$'):
            return value
        if value == '$available':
            return (set(checked['sha']['entries']) | set(checked['sha_entries']['entries'])
                    | set(checked['sha512_digest']['entries'])
                    | {checked['sha_finalizer']['entry'], checked['sha512_final']['entry']})
        key, *fields = value[1:].split('/')
        item = values[key]
        for field in fields:
            item = item / field if isinstance(item, Path) else item[field]
        return item

    def call(row):
        _, worker, args, kwargs = row
        return workers[worker](*argument(args), **{k: argument(v) for k, v in kwargs.items()})

    plan = json.loads((work / 'plan').read_bytes())
    with ThreadPoolExecutor(max_workers=2) as pool:
        for row, report in zip(plan['parallel'], pool.map(call, plan['parallel']), strict=True):
            checked[row[0]] = report
    for row in plan['serial']:
        name = row[0]
        report = call(row)
        if name == '@guard_run':
            generation = report['proof_directory']
            require(Path(generation).name == generation and generation.startswith('proofs-'),
                    'invalid guard proof directory')
            values['proofs'] = stage / 'guard-package' / generation
        elif name.startswith('@'):
            observations[name[1:]] = report
        elif name:
            checked[name] = report
    write_json(work / 'checked', checked)
    write_json(work / 'observations', observations)


if __name__ == '__main__' and sys.argv[1:2] == ['--progress-observations']:
    progress_observations(*(Path(p).resolve() for p in sys.argv[2:]))
    sys.exit(0)


if __name__ == '__main__' and sys.argv[1:2] == ['--execution-bounds']:
    args = argparse.ArgumentParser(prog='control_bounds.sh', description='Check finite execution bounds.')
    args.add_argument('--mode', choices=('bounds', 'widths', 'empty', 'bulk'), default='bounds')
    for key in ('image', 'core', 'out'):
        args.add_argument('--'+key, type=Path, required=True)
    args.add_argument('--replay', type=Path)
    opts = args.parse_args(sys.argv[2:])
    if opts.replay and opts.mode != 'bounds':
        args.error('--replay applies only to bounds')
    answer = execution_bounds(Image(opts.image), json.loads(opts.core.read_bytes()), opts.out, opts.replay, mode=opts.mode)
    if opts.mode == 'bounds':
        for label in ('transitive', 'local'):
            print(label, answer[label]['core_entries'], 'Core entries')
    else:
        print(answer['entries'])
    sys.exit(0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--prefix-only", action="store_true", help="replay only the compact prefix loop")
    modes.add_argument("--leaf-domains", action="store_true", help="check prefix and UTF reader handoffs")
    modes.add_argument("--writers", action="store_true", help="check public writers or guarded fixture returns")
    for key in ("image", "core", "out", "control"):
        parser.add_argument("--" + key, type=Path, required=True)
    for key in ("readers", "fixtures", "domains", "prefix", "utf8", "vector", "scalar",
                "bulk", "acyclic", "normal", "reload", "unit"):
        parser.add_argument("--" + key, type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[])
    a = parser.parse_args()
    leaf = (a.prefix, a.utf8, a.vector, a.scalar)
    guard_files = (a.normal, a.reload, a.unit)
    if not a.writers and any((a.bulk, a.acyclic, *guard_files)):
        parser.error("writer proof inputs require --writers")
    if not a.writers and not a.leaf_domains and any(leaf):
        parser.error("prefix and UTF proof inputs require --leaf-domains or --writers")
    if a.writers:
        if not all((a.bulk, a.acyclic, a.utf8, a.scalar, a.vector)) or any((a.readers, a.fixtures, a.prefix, a.domains, a.library)):
            parser.error("--writers requires --bulk, --acyclic, --utf8, --vector and --scalar")
        if any(guard_files) and not all(guard_files):
            parser.error("guarded writers require --normal, --reload and --unit")
        answer = writers(Image(a.image), json.loads(a.core.read_bytes()), a.out, bulk=a.bulk, control=a.control,
                         utf8=a.utf8, vector=a.vector, scalar=a.scalar, acyclic=a.acyclic,
                         normal=a.normal, reload=a.reload, unit=a.unit)
        print(len(answer['entries']), 'normal guarded fixture returns' if a.normal else 'complete writer entry bounds')
    elif a.leaf_domains:
        if not a.readers or not all(leaf) or any((a.domains, a.fixtures, a.library)):
            parser.error("--leaf-domains requires --readers, --prefix, --utf8, --vector and --scalar")
        answer = leaf_domains(Image(a.image), json.loads(a.core.read_bytes()), a.out, readers=a.readers,
                              prefix=a.prefix, utf8=a.utf8, vector=a.vector, scalar=a.scalar, bounds=a.control)
        print(f"Verified {len(answer['prefix_sites'])} linked prefix handoffs and the UTF-8 reader handoff")
    elif a.prefix_only:
        if any((a.readers, a.fixtures, a.domains, a.library)):
            parser.error("--prefix-only takes no caller domains or proof libraries")
        answer = prefix_control(Image(a.image), json.loads(a.core.read_bytes()), a.out, a.control)
        print(answer["abstract_states"], "compact prefix states, bound", answer["bound"])
    else:
        if not all((a.readers, a.fixtures, a.domains)):
            parser.error("composed replay requires --readers, --fixtures and --domains")
        answer = run(Image(a.image), json.loads(a.core.read_bytes()), a.out, a.control,
                     a.readers, a.fixtures, a.domains, a.library)
        print(len(answer["entries"]), "Core return bounds,", len(answer["handoffs"]), "linked handoffs")
