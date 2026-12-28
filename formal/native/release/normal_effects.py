"""Check native normal-return values and memory effects against one linked Norito Core."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from core_verify import RELEASE_ENCODER, SELECTED
from crc16 import run as check_crc16
from crc64_machine import check as check_crc64
from flow import PIN, linkage, words
from macho import Image, proof_inventory, require
from norito import digest, sha, write_json
from release import fields
from release.acyclic_progress import compile_module
from release.crc64_progress import check_span as crc_wrapper
from text_copy import run as check_copy
from text_object import run as check_text
from utf8 import run as check_utf8
from utf8_core import check as source_utf8

FAMILIES = ('core', 'encoder', 'crc64', 'crc16', 'text', 'sha', 'frames', 'literals', 'fields', 'containers', 'closed')


def compose(mode, data, *raw):
    return json.loads(run_checker("release/effect_groups", [mode], [encoded(data), *raw]))


def qualified(fn):
    name = fn["name"]
    return name["module"] + "::" + name["name"]


def check_scalar(imagefile, corefile, out, previous=None, log=None, *, selected=SELECTED):
    cmd = [sys.executable, HERE.parent/'core_verify.py', '--object', imagefile,
           '--core', corefile, '--output', out]
    for name in sorted(selected):
        cmd.extend(['--only', name])
    if previous is not None:
        cmd.extend(['--replay', previous])
    subprocess.run(cmd, check=True, stdout=log, stderr=subprocess.STDOUT if log else None)
    result = json.loads((out/'core-results.json').read_bytes())
    compose("selection", {"expected": sorted(selected), "actual": [r["name"] for r in result["entries"]]})
    return result


def check_encoder(imagefile, corefile, out, replay=None):
    return check_scalar(imagefile, corefile, out, replay, selected=RELEASE_ENCODER)


def check_sha(image, core, out):
    import sha_compress, sha_digest, sha_final, sha_initial, sha_padding, sha_test_entries, sha_update

    rows = []
    def validate(functions):
        compose("sha", {"functions": functions,
                        "rows": [{"name": r["name"], "requires_entries": r.get("requires_entries", [])}
                                 for r in rows]})

    for lift in (sha_padding, sha_initial, sha_compress, sha_update, sha_final, sha_digest):
        rows.extend(lift.run(image, core, out / lift.__name__.replace("_", "-")))
        validate([r["name"] for r in rows])
    rows.extend(sha_test_entries.run(image, core, out / "sha-tests", {r["name"] for r in rows}))
    validate(list(map(qualified, core["fns"])))
    return rows


def check_frames(image, core, out, *, imagefile, corefile, definitions):
    import header_write, frame_write, frame_read, frame_closed
    from release import control_bounds, streaming_header, streaming_range, streaming_range_contract

    rows = [header_write.run(image, core, out / "header"),
            *frame_write.run(image, core, out / "write"),
            *frame_read.run(image, core, out / "read"),
            *frame_closed.run(image, core, out / "closed")]
    functions = list(map(qualified, core["fns"]))
    images = []
    if "frame::inspect_header_bounded" in functions:
        require(all((imagefile, corefile, definitions)), "streaming source bridge needs the exact release inputs")
        control_bounds.prove(image, core, out / "bounds")
        checked = streaming_header.run(image, core, out / "bounded", out / "bounds")
        crc = streaming_range.run(image, core, out / "range")
        bridge = streaming_range_contract.run(imagefile, corefile, definitions, out / "range", out / "range-source")
        images = [r["image_sha256"] for r in (checked, crc, bridge)]
        rows.extend([
            {"name": "frame::inspect_header", "reachable_words": 2,
             "assumes": ["inspect_header_bounded"], "domain": checked["domain"]},
            {"name": "frame::inspect_header_bounded", "reachable_words": checked["reachable_header_words"],
             "assumes": ["read_word"], "domain": checked["domain"]},
            {"name": crc["name"], "reachable_words": len(image._function_bytes(crc["start"])) // 4,
             "assumes": [], "domain": crc["domain"], "theorem": bridge["theorem"]},
        ])
    deps = compose("frames", {"functions": functions, "images": images,
                              "rows": [{"name": r["name"], "assumes": r["assumes"]} for r in rows]})
    for row, patch in zip(rows, deps, strict=True):
        row.update(patch)
    return rows


def check_literals(image, core, out):
    import core_closed, literal_cache, literal_io
    from package_closed import PackageCalls, reject_bad_loans

    class WithCache(PackageCalls):
        helper_total = True

    operations = literal_io.run(image, core, out / "public")
    helper = literal_cache.run(image, core, out / "cache")
    names = [r["name"] for r in operations]
    fixtures = compose("fixtures", [qualified(f) for f in core["fns"] if f["test"]])
    closed = core_closed.run(image, core, out / "closed", set(names) | {"literal::prefix_crc"},
                             names=set(fixtures), call_model=WithCache)
    controls = reject_bad_loans(image, core, literals_only=True)
    changes = compose("literals", {"operations": names, "fixtures": fixtures, "controls": controls,
                                   "closed": [[r["name"], bool(r["excluded_paths"])] for r in closed]})
    rows = [*operations, *closed]
    for row, patch in zip(rows, changes, strict=True):
        if patch.get("cache_helper_total"):
            row["cache_helper"] = helper
        row.update(patch)
    return rows


class TracePC:
    """Expose the instruction about to execute to a caller observation."""
    def __init__(self, routine):
        self.routine = routine
        self.base = routine.base
        self.pc = None

    def get(self, pc):
        self.pc = pc
        return self.routine.get(pc)


def writer_domains(image, core):
    """Capture ABI facts before the independent callers apply each callee."""
    from itertools import product
    import arrays
    import field_marks
    import span_calls
    from collection_calls import Ptr
    from text_object import SIZE
    from utf8 import Routine

    class Scalar(span_calls.Caller):
        def branch_link(self, address, target):
            require(address == target and not self.events, 'incorrect text or wide target')
            self.events.append('forward')
            self.x = {i: v for i, v in self.x.items() if 19 <= i <= 29 or i == 31}
            self.x.update({0: self.ok, 1: 'final' if self.ok else 0, 30: 'continuation'})
            self.cmp, self.q = None, {}

        def verify(self):
            require(self.events == ([] if self.failed else ['forward']), 'missing or extraneous delegation')

    for evaluator in (span_calls, arrays, field_marks):
        evaluator.bind(core)
    entries = {qualified(core['fns'][i]): pair for i, pair in image.core_entries(core).items()}
    targets = {name: base for name, (base, _) in entries.items()}
    spans = dict(put=targets['payload::put_span'], get=targets['payload::get_prefix'],
                 utf=targets['simdutf8::valid_utf8'])
    observed, seen = {}, {}

    def register(state, index):
        x = state.x.get(index)
        if not isinstance(x, Ptr):
            return x
        off = x.off + state.frame if x.area == 'stack' else x.off
        origin = None
        if x.area in ('stack', 'desc', 'srcDesc', 'schemaDesc'):
            data = state.read(x, 16)
            for name in ('desc', 'srcDesc', 'schemaDesc'):
                if name in state.sizes and data == state.read(Ptr(name), 16):
                    origin = name
                    break
        return [x.area, off, origin]

    def capture(address, expected):
        row = [caller, trace.base + trace.pc, address, state.frame,
               *(register(state, i) for i in range(4)), getattr(state, 'tagged', False),
               getattr(state, 'room', None), list(getattr(state, 'events', ())), state.layout]
        observed[encoded(row)] = row
        delegate(address, expected)

    def facts():
        return dict(targets=[[addr, name] for name, addr in targets.items()],
                    observed=list(observed.values()), text_bytes=SIZE)

    plan = json.loads(run_checker('release/writer_domains', ['plan'], []))
    for module, name, axes in plan:
        caller = module + '::' + name
        trace = TracePC(Routine(*entries[caller]))
        for args in product(*axes):
            if name in ('seal', 'finish_field'):
                state = field_marks.Marker(name, *args)
                dest = targets['frame::seal_frame' if name == 'seal' else 'payload::finish_field']
            elif name in ('write_array', 'write_text', 'write_wide'):
                cls = arrays.ArrayCaller if name == 'write_array' else Scalar
                state = cls(module, name, *args)
                dest = targets['text::write' if name == 'write_text' else 'payload::'+name]
                if name == 'write_wide':
                    state.x.update({2: 'low', 3: 'high'})
                elif name == 'write_text':
                    state.x[2] = Ptr('text')
            else:
                state, dest = span_calls.Caller(module, name, *args), spans
            delegate = state.branch_link
            state.branch_link = capture
            try:
                state.exec(trace, dest)
                state.verify()
            except (ValueError, KeyError, TypeError):
                # If a pre-call loan also failed, report that earlier failure.
                if observed:
                    run_checker('release/writer_domains', ['loans'], [encoded(facts())])
                raise
            finally:
                del state.branch_link
        seen[caller] = len(trace.routine.seen)
    routines, raw = [], bytearray()
    for name in sorted(seen, key=targets.get):
        raw.extend(entries[name][1])
        routines.append([name, targets[name], len(raw), seen[name]])
    doc = dict(facts(), routines=routines)
    return json.loads(run_checker('release/writer_domains', ['prove'], [encoded(doc), raw],
                                  trailing=[HERE/'forward_domains.lean.inc']))


# The order is the kind index in reader_calls. Each native projection returns
# all result rows, visited PCs, distinct pre-call histories and collection axes.
READERS = ('get_span', 'next_element', 'next_entry', 'open_entries', 'open_map', 'open_sequence',
           'read_bytes', 'read_field', 'get_tagged', 'read_option', 'read_result', 'read_string')


def reader_cases(name, base, body, prefix, utf, control=False):
    args = [READERS.index(name), base, prefix, utf]
    mode = 'control' if control else 'rows'
    return json.loads(run_checker('release/reader_calls', [mode], [encoded(args), body]))


class Domains:
    """Collect reader execution facts for a separate linked transfer scan."""
    def __init__(self, image, core):
        self.entries = {}
        self.raw = bytearray()
        self.routines = []
        for i, (pc, body) in image.core_entries(core).items():
            name = qualified(core['fns'][i])
            self.entries[name] = (pc, body)
            self.raw.extend(body)
            self.routines.append([name, pc, len(self.raw)])
        self.image_hash = sha(image.data)
        self.core_hash = sha(encoded(core))
        self.observations = []

    def project(self, name):
        _, short = name.split('::')
        records, seen, observations, axes = reader_cases(
            short, *self.entries[name], self.entries['payload::get_prefix'][0],
            self.entries['simdutf8::valid_utf8'][0])
        self.observations.extend([name, *row] for row in observations)
        return records, seen, axes

    def feed(self, name, routine):
        """Serve the original theorem generator in its exact case order."""
        records, seen, _ = self.project('payload::' + name)
        routine.seen.update(seen)
        return iter(records)

    @staticmethod
    def outcome(records, args):
        row = next(records, None)
        require(row is not None and row[:-1] == list(args), 'reader proof case order changed')
        return row[-1]

    def prove(self, out, replay=None):
        from release.checksum_domains import lean

        doc = dict(image=self.image_hash, core=self.core_hash, routines=self.routines,
                   observed=self.observations)
        manifest, source = json.loads(run_checker('release/reader_domains', [], [encoded(doc), self.raw],
                                                  trailing=[HERE/'container_domains.lean.inc']))
        if replay is not None:
            require(json.loads(Path(replay).read_bytes()) == manifest, 'stale release reader domain evidence')
        lean(out.resolve(), 'ReaderDomains', source)
        write_json(out/'domains.json', manifest)
        return manifest


def check_collections(image, core, out, available, domains):
    from collection_calls import kernel, prove
    from core_binding import binding_digest

    require('payload::get_prefix' in available, 'missing release get_prefix callee proof')
    mods = {'collections': {*READERS[1:6], 'can_advance'},
            'payload': {'get_span', 'read_bytes', 'read_field', 'read_length', 'read_count'}}
    fns = [f for f in core['fns'] if f['name']['name'] in mods.get(f['name']['module'], set())]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in
             ('Entries', 'Entry', 'Span', 'Word', 'Layout', 'Option') for k in ('Struct', 'Enum'))]
    require(binding_digest(core, [fns, types]) == '2f198d40f7ddd20bfa8006b9849e775df5c6e79ad4088faa784bb4cc19886e2a',
            'Core collection operations or data types changed')
    rows, kernels = {}, []
    for name in READERS[:8]:
        payload = name in mods['payload']
        full = ('payload::' if payload else 'collections::') + name
        records, seen, axes = domains.project(full)
        kernels.append(kernel(name, axes, records, 'get_span' if payload else name))
        rows[full] = len(seen)
    prove(out, kernels)
    return rows


def check_tags(image, core, out, available, domains):
    import tagged_read

    require('payload::get_prefix' in available, 'release tagged readers require the release prefix proof')
    records = {}

    def observe(routine, target, args):
        name = args[0]
        if name not in records:
            records[name] = domains.feed(name, routine)
        return domains.outcome(records[name], args[1:])

    rows = tagged_read.run(image, core, out, observe, 'get_prefix')
    require(all(next(it, None) is None for it in records.values()), 'unused tagged result')
    return rows


def check_spans(image, core, out, available, domains):
    from itertools import product
    import encoder_calls
    from length_write import prove
    import span_calls
    from utf8 import Routine

    needed = {'payload::get_prefix', 'payload::put_span', 'simdutf8::valid_utf8', 'text::write'}
    require(needed <= available, 'missing release span or text callee: ' + str(needed-available))
    span_calls.bind(core)
    encoder_calls.bind(core)
    records = None

    def observe(module, name, args, routine, targets):
        nonlocal records
        if name != 'read_string':
            return span_calls.checked_case(module, name, args, routine, targets)
        if records is None:
            records = domains.feed(name, routine)
        return domains.outcome(records, args)

    def routine(module, name):
        return Routine(*domains.entries[module+'::'+name])

    rows = span_calls.wrappers(routine, out/'spans', observe, 'get_prefix')
    require(records is not None and next(records, None) is None, 'unused string result')
    r = routine('encoder', 'write_text')
    target = routine('text', 'write').base
    axes = product(range(3), range(2), range(2), range(2), range(2))
    values = bytes(encoder_calls.trace(r, 'write_text', target, *args) for args in axes)
    require(len(r.seen) == len(r.words), 'uninterpreted text writer forwarding instruction')
    prove([run_checker('release/reader_calls', ['text'], [values]).decode()], out/'text-forwarding')
    rows['encoder::write_text'] = len(r.seen)
    return rows


def check_containers(image, core, out, available, replay_domains=None):
    from release import array_read_progress, span_writer_result, string_results
    domains = Domains(image, core)
    entries = [(qualified(core["fns"][i]), pc, raw) for i, (pc, raw) in image.core_entries(core).items()]
    stubs, _ = linkage(image)
    entries.extend((name, pc, b"") for pc, name in stubs.items())
    code = bytearray()
    routines = []
    for name, pc, raw in sorted(entries):
        code.extend(raw)
        routines.append((name, pc, len(code)))
    established = set(available)
    rows = []
    dependent = (established, domains)
    for folder, lift, extra in (
        ("writers", span_writer_result.check_prefix_writers, ()),
        ("readers", string_results.check_prefix_containers, ()),
        ("bulk", span_writer_result.check_bulk, ()), ("arrays", array_read_progress.check_containers, ()),
        ("collections", check_collections, dependent),
        ("tags", check_tags, dependent), ("spans", check_spans, dependent),
    ):
        counts = lift(image, core, out / folder, *extra)
        group = compose("containers", {"routines": routines, "available": sorted(established),
                                       "pending": list(counts.items())}, code)
        rows.extend(group)
        established.update(row["name"] for row in group)
    compose("complete", [r["name"] for r in rows])
    domains.prove(out / "reader-domains", replay_domains)
    return rows


def check_fixtures(image, core, out, available):
    import core_closed, package_closed

    names = compose("units", sorted(core_closed.CASES | package_closed.NAMES))
    rows = core_closed.run(image, core, out / "units", available, names=set(names), call_model=package_closed.PackageCalls)
    return [*rows, package_closed.text_fixture(image, core, out, available, release=True)]


def check_text_entries(image, core, stage):
    source = stage / "utf8-source"
    source.mkdir(parents=True, exist_ok=True)
    source_utf8(core, source)
    entries = [
        {"name": name, "reachable_words": count,
         "domain": "valid span bounds" if name.endswith("::utf8_words") else "valid slice descriptors",
         "requires_entries": ["simdutf8::valid_utf8"] if name == "payload::valid_utf8" else []}
        for name, count in check_utf8(image, core, release=True).items()
    ]
    for full_source in (False, True):
        destination = stage / ("payload-copy" if full_source else "text-copy")
        destination.mkdir()
        entries.append(check_copy(image, core, destination, full_source=full_source))
    for name, count in check_text(image, core, stage / "text-object", release=True).items():
        entries.append({"name": name, "reachable_words": count,
                        "requires_entries": ["simdutf8::valid_utf8"] if name == "text::assign" else []})
    return entries


def count_rows(counts, dependencies=None):
    return [{"name": name, "reachable_words": count, "requires_entries": (dependencies or {}).get(name, [])}
            for name, count in counts.items()]


def generated_routines(image, core, crc, a2, literal_rows):
    formatter = next(row for row in literal_rows if row["name"] == "literal::format")
    require(formatter["cache_helper_total"], "incomplete literal cache contract")
    adapter = "_norito_generated_main"
    require(adapter in a2["entries"], "missing entry adapter proof")
    contracts = {
        crc["symbol"]: "CRC64 copy and polynomial recurrence",
        formatter["cache_helper"]["symbol"]: formatter["cache_helper"]["postcondition"],
        adapter: "Darwin library Unit entry adapter",
    }
    entries = {address for address, _ in image.core_entries(core).values()}
    routines = []
    for address in sorted(set(image.starts) - entries):
        symbol, code = image.function(address)
        require(symbol in contracts, "unproved generated routine " + symbol)
        routines.append({"symbol": symbol, "address": address, "bytes": len(code),
                         "machine_sha256": sha(code), "property": contracts[symbol]})
    require({row["symbol"] for row in routines} == contracts.keys(), "missing generated routine")
    return routines


def leaf_producers(image, core, stage, imagefile, corefile, definitions):
    return {
        'crc16': lambda: count_rows(
            {'literal::'+name: count for name,count in check_crc16(image, core, release=True).items()},
            {'literal::checksum':['literal::prefix_crc']}
        ),
        'text': lambda: check_text_entries(image, core, stage),
        'sha': lambda: check_sha(image, core, stage),
        'frames': lambda: check_frames(image, core, stage/'frames', imagefile=imagefile,
                                     corefile=corefile, definitions=definitions),
        'literals': lambda: check_literals(image, core, stage/'literals'),
        'fields': lambda: fields.run(image, core, stage/'fields'),
    }


def dependent_groups(image, core, stage, groups, replay_domains=None):
    available = {row['name'] for rows in groups.values() for row in rows}
    groups['containers'] = check_containers(image, core, stage/'containers', available, replay_domains)
    available.update(row['name'] for row in groups['containers'])
    groups['closed'] = check_fixtures(image, core, stage/'closed', available)
    return groups


def adapter(image, stage):
    """Check the two-word Darwin C entry returns integer zero for all input registers."""
    pc, raw = image.symbol('_norito_generated_main')
    require(len(raw) == 8, 'unexpected generated Unit adapter size')
    machine = words(raw)
    code = ("import Lean\n"+(HERE/'progress.lean.inc').read_text()+
            "\nnamespace NativeUnitAdapter\nopen Norito.Release.Progress\n"+
            f"def raw : List Nat := {machine}\n"+
            "def run (code : List Nat) (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) := do\n"
            "  let [.movz d v, .ret] ← decodeAll code | none\n"
            "  let after := write regs d v\n"
            "  return (after 30, after, sp, mem)\n"
            "theorem unitAdapter (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :\n"
            "    run raw regs sp mem = some (regs 30, write regs 0 0, sp, mem) := by rfl\n"
            "theorem changedResult (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :\n"+
            f"    run {[machine[0]^32,machine[1]]} regs sp mem = some (regs 30, write regs 0 1, sp, mem) := by rfl\n"+
            "end NativeUnitAdapter\nopen Lean in\nrun_cmd do\n"
            "  for nm in [``NativeUnitAdapter.unitAdapter,``NativeUnitAdapter.changedResult] do\n"
            "    for ax in ← collectAxioms nm do\n"
            "      unless #[`propext,`Quot.sound,`Classical.choice].contains ax do throwError \"unexpected axiom {ax}\"\n"
            "#print axioms NativeUnitAdapter.unitAdapter\n")
    stage.mkdir(parents=True,exist_ok=True)
    verified = compile_module(stage,'NativeUnitAdapter',code,[stage,PIN/'.lake/build/lib/lean'])
    return dict(symbol='_norito_generated_main',address=pc,machine_sha256=sha(raw),
                proof_sha256=verified,property='Darwin C entry returns integer zero without writing memory.')


def index(imagefile, corefile, stage, groups, *, compare=None):
    from release.verify import verification_sources
    image = Image(imagefile)
    source = corefile.read_bytes()
    core = json.loads(source)
    require(set(groups) == set(FAMILIES), 'incomplete native effect-family inventory')
    groups = {family: groups[family] for family in FAMILIES}
    evidence, callees = proof_inventory(image, core, groups)
    require(all(evidence.values()),'missing native return/effect evidence for '+
            ', '.join(name for name,rows in evidence.items() if not rows))
    require(all(set(deps) <= evidence.keys() for deps in callees.values()),'unproved native Core callee')
    generated = adapter(image, stage/'adapter')
    helper = json.loads((stage/'crc64/helper.json').read_bytes())
    require(helper['image_sha256'] == sha(image.data),'native CRC64 proof belongs to another image')
    generated_rows = generated_routines(image, core, helper, {'entries':[generated['symbol']]}, groups['literals'])
    require(any(row['machine_sha256'] == generated['machine_sha256'] and row['symbol'] == generated['symbol']
                for row in generated_rows), 'generated entry adapter differs')
    helper_names = {r['symbol'] for r in generated_rows}
    require(all(set(row.get('requires_helpers', [])) <= helper_names for rows in evidence.values() for row in rows),
            'an entry depends on an unchecked helper')
    write_json(stage/'entry-proofs.json',evidence)
    write_json(stage/'linked-callees.json',callees)
    rules = verification_sources()
    write_json(stage/'verification-sources.json',rules)
    report = dict(image_sha256=sha(image.data),core_sha256=sha(source),
                  core=digest('core',source.removesuffix(b'\n')),core_entries=len(evidence),
                  compiler_generated_routines=generated_rows,unit_adapter=generated,
                  proof_families={k:len(v) for k,v in groups.items()},
                  evidence_sha256=sha((stage/'entry-proofs.json').read_bytes()),
                  callees_sha256=sha((stage/'linked-callees.json').read_bytes()),
                  verification_sources_sha256=sha((stage/'verification-sources.json').read_bytes()),
                  scope='Native result and effect obligations on each entry’s stated ABI domain.',
                  whole_package_functional_refinement=False)
    if compare:
        previous = json.loads(compare.read_bytes())
        for key in ('image_sha256','core_sha256','evidence_sha256','callees_sha256','unit_adapter'):
            require(previous[key] == report[key], 'normal-return replay changed '+key)
    write_json(stage/'normal-effects.json',report)
    return report


def index_witnesses(archive, destination):
    """Index advisory LRAT witnesses by the exact DIMACS bytes emitted by Lean."""
    destination.mkdir(parents=True,exist_ok=True)
    for cnf in sorted(archive.rglob('problem.cnf')):
        proof = cnf.parent/'refutation.lrat'
        if not proof.is_file():
            continue
        with cnf.open('rb') as source:
            key = hashlib.file_digest(source, 'sha256').hexdigest()
        entry = destination/key
        if not entry.exists():
            entry.symlink_to(cnf.parent.resolve(),target_is_directory=True)


@contextmanager
def witnesses_from(archive):
    if not archive:
        yield
        return
    key = 'MAKOTO_CORE_WITNESS_INDEX'
    previous = os.environ.get(key)
    with tempfile.TemporaryDirectory(prefix='norito-effect-witnesses-') as tmp:
        index_witnesses(archive,Path(tmp))
        os.environ[key] = tmp
        try:
            yield
        finally:
            if previous is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = previous


def proof_directory(reportfile, report):
    archive = report.get('proof_directory', '.')
    require(archive == '.' or (Path(archive).name == archive and archive.startswith('proofs-')),
            'invalid normal effect archive name')
    return reportfile.resolve().parent/archive


def compare_replay(image, corefile, reportfile, groups):
    """Compare all regenerated native rows after the source-bound qualifier checked their proofs."""
    report = json.loads(reportfile.read_bytes())
    require(report['image_sha256'] == sha(image.data) and report['core_sha256'] == sha(corefile.read_bytes()),
            'normal effect receipt has different inputs')
    require(set(groups) - {'saniwa-a2'} == set(FAMILIES), 'incomplete regenerated normal effects')
    exact_groups = {family: groups[family] for family in FAMILIES}
    actual, loaded = proof_inventory(image, json.loads(corefile.read_bytes()), exact_groups)
    for name, key, checked in [('entry-proofs.json','evidence_sha256',actual),
                               ('linked-callees.json','callees_sha256',loaded)]:
        data = (proof_directory(reportfile,report)/name).read_bytes()
        require(sha(data) == report[key] and json.loads(data) == json.loads(json.dumps(checked)), 'native proof replay changed '+name)
    return sha(reportfile.read_bytes())


def run(imagefile, corefile, definitions, stage, previous=None):
    from release.verify import verification_sources
    imagefile,corefile,definitions,stage = (p.resolve() for p in (imagefile,corefile,definitions,stage))
    stage.mkdir(parents=True,exist_ok=True)
    rules = verification_sources()
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    source, linked = sha(corefile.read_bytes()), sha(image.data)
    replay = proof_directory(previous,json.loads(previous.read_bytes())) if previous else None
    producers = leaf_producers(image,core,stage,imagefile,corefile,definitions)
    producers.update(core=lambda:check_scalar(imagefile,corefile,stage/'core',replay/'core/core-results.json' if replay else None)['entries'],
                     encoder=lambda:check_encoder(imagefile,corefile,stage/'encoder',replay/'encoder/core-results.json' if replay else None)['entries'])
    def crc():
        out = stage/'crc64'
        h = check_crc64(imagefile,'_mk_crc64_xz_copy',True,out/'helper')
        write_json(out/'helper.json',h)
        return [crc_wrapper(image,core,h,out/'wrapper')]
    producers['crc64'] = crc
    for key in producers:
        (stage/key).mkdir(parents=True,exist_ok=True)
    def check(name):
        return name,producers[name]()
    with ThreadPoolExecutor(max_workers=3) as pool:
        groups = dict(pool.map(check, producers))
    dependent_groups(image,core,stage,groups,replay/'containers/reader-domains/domains.json' if replay else None)
    for key,rows in groups.items():
        write_json(stage/key/'entries.json',dict(checker=key,entries=rows,core_sha256=source,image_sha256=linked))
    require(sha(imagefile.read_bytes()) == linked and sha(corefile.read_bytes()) == source,'native inputs changed')
    require(rules == verification_sources(), 'proof rules changed during native effect verification')
    return index(imagefile,corefile,stage,groups,compare=previous)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','definitions','out'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--witnesses',type=Path,help='reuse matching LRAT refutations from a previous proof tree')
    cli.add_argument('--replay',type=Path,help='recheck retained scalar/encoder and reader proofs and compare all entry rows')
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'proofs'
        archive = args.witnesses
        if not archive and args.replay:
            archive = proof_directory(args.replay,json.loads(args.replay.read_bytes()))
        with witnesses_from(archive):
            report = run(args.image,args.core,args.definitions,stage,args.replay)
        archive = Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        write_json(out/'normal-effects.json',dict(report,proof_directory=archive.name))
    print(f'Checked native return and effect obligations for {report["core_entries"]} Core entries.')
