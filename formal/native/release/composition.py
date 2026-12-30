"""Replay interprocedural loan, progress and stack-check proofs for one release library."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, execution_bounds, failure_flow, frame_progress, run_checker, literal_replay, checksum_domains, forward_domains, release_lean, sha_loans, sha_ranks
from core_binding import check_containers, memory_domains
from macho import PIN, linkage, signed, words
from release.acyclic_progress import compile_module
from macho import Image, require
from norito import PACKAGE, ROOT, bind_source, command, parse_source_verification, sha, snapshot_source, write_json
from native_suite import proof_sources, return_stage
from package_closed import PackageCalls
from core_closed import abi_layout, closed_theorem, execute
from core_expr import Terms, boolean
from core_stack import StackPointer, stack_read
from utf8 import release_proof as utf8_release
from norito import build as linked_build


GUARD_FAMILIES = {"body", "reload", "normal", "flow", "linked", "typed"}


def guard_module(folder, name):
    require(name.isidentifier(), "invalid guard proof name")
    path = folder / (name + ".lean")
    require(path.is_file() and path.with_suffix(".olean").is_file(), f"missing guard proof {name}")
    return sha(path.read_bytes())


def guard_packet(image, core, guards, names, failure_imports, reports, folders, normal_sha):
    """Read the independent module bytes and the actual failure instructions."""
    require(set(reports) == GUARD_FAMILIES, "incomplete protected guard evidence")
    sources = dict(body="PackageGuardBodies", reload="GuardReload", flow="FailureExcluded", linked="ProtectedNoFailure")
    modules = {key: guard_module(folders[key], name) for key, name in sources.items()}
    modules["normal"] = [
        dict(model=name, normal=guard_module(folders["normal"], name),
             typed=guard_module(folders["typed"], "Admitted" + name))
        for name in (entry["model"] for entry in reports["normal"]["entries"])
    ]
    sites = [dict(site, name=names[site["start"]], failure_word=words(image.read(site["failure"], 4))[0])
             for site in guards["sites"]]
    failures = [dict(row, pc=pc) for pc, row in failure_imports.items()]
    data = dict(image=sha(image.data), core=sha(encoded(core)), starts=sorted(image.starts), sites=sites,
                failure_stub=guards["failure_stub"], normal_sha=normal_sha, failures=failures,
                reports=reports, modules=modules)
    folder = HERE / "guard_inventory"
    templates = [folder / "GuardFailureCalls.lean.inc", folder / "GuardFailure.json.in"]
    return json.loads(run_checker("release/guard_inventory", ["protected"], [encoded(data)], trailing=templates))


def join_guards(image, core, guards, names, imports, reports, folders, normal_sha, control, out):
    failures = {r["pc"]: r for r in imports if r["callee"] == "___stack_chk_fail"}
    source, rows = guard_packet(image, core, guards, names, failures, reports, folders, normal_sha)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = [out, folders["linked"], folders["flow"], folders["reload"], control, PIN / ".lake/build/lib/lean"]
    proof = compile_module(out, "GuardFailureCalls", source, deps)
    write_json(out / "failure-sites.json", rows)
    return dict(excluded_import_calls=len(rows), typed_variants=reports["typed"]["typed_variants"],
                guarded_entries=len(rows), proof_sha256=proof, sites_sha256=sha((out / "failure-sites.json").read_bytes()),
                theorem="Norito.Release.CallComposition.excluded",
                domain={"linked": reports["linked"]["domain"], "typed": reports["typed"]["domain"]})


def transfer_observations(mode, image, core, checks=None):
    imports, probes = linkage(image)
    packet = dict(functions=image._functions, symbols=image.text_symbols(),
                  entries=image._entry_addresses(core), imports=sorted(imports.items()),
                  probes=sorted(probes))
    inputs = [encoded(packet), encoded(core), image.data]
    if checks is not None:
        inputs.append(encoded(checks))
    try:
        return json.loads(run_checker("release/guard_inventory", [mode], inputs))
    except ValueError as error:
        # The mutation suite compares the specific failed check.
        raise ValueError(str(error).splitlines()[0]) from error


def inventory(image, core):
    names, calls, imports, probes = transfer_observations("transfers", image, core)
    return dict(names), {r["pc"]: r for r in calls}, {r["pc"]: r for r in imports}, set(probes)


def collect(image, core, checks):
    return transfer_observations("collect", image, core, checks)


def rules():
    return proof_sources("composition")


class FixtureDomains(PackageCalls):
    """Expose the fetched instruction to the independent closed fixture evaluator."""
    helper_total = True

    def __init__(self, core, image, terms, available, address, raw):
        super().__init__(core, image, terms, available)
        self.start, self.code = address, words(raw)
        self.calls = {}

    def step(self, word, regs, get, put):
        self.instruction = word
        return super().step(word, regs, get, put)

    def site(self, dest):
        # Guard and progress observers need the exact PC before invocation.
        word = self.instruction
        require(word >> 26 == 37, "fixture handoff is not a BL instruction")
        pc = dest - 4 * signed(word % 2**26, 26)
        index = (pc - self.start) // 4
        require(pc % 4 == 0 and 0 <= index < len(self.code) and self.code[index] == word,
                "fixture call does not resolve to this callee")
        return pc

    def invoke(self, dest, regs, get):
        condition = super().invoke(dest, regs, get)
        self.calls.setdefault((self.instruction, dest), []).append(condition)
        return condition


class ChangedSlot(Exception):
    """Stop the independent evaluator at the altered indirect return."""


class UnitObserver(FixtureDomains):
    """Capture fetch ancestry and ABI arguments from the forked evaluator."""
    def __init__(self, core, image, t, names, start, raw, stop=None):
        super().__init__(core, image, t, names, start, raw)
        self.steps, self.visits, self.loans = [], {}, {}
        self.stop = stop

    def step(self, word, regs, get, put):
        rn = word >> 5 & 31
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        # Forks copy regs. Each child refers to the exact preceding fetch.
        self.steps.append([regs.get("guardStep", 0), word, len(regs.get(-3, ())),
                           base.offset if isinstance(base, StackPointer) else None])
        regs["guardStep"] = len(self.steps)
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        pc = self.site(dest)
        cache = dest == self.cache_entry
        callee = dest
        if cache:
            callee, = [a for a, (name, _) in self.entries.items() if name == "literal::format"]
        name, fn = self.entries[callee]
        self.visits.setdefault((pc, dest), []).append([regs["guardStep"], len(regs[-3])])
        loans = self.loans.setdefault((pc, dest), set())

        def add(pointer, size, label):
            require(isinstance(pointer, StackPointer), "mutable loan lacks a private stack base")
            if (pc, label) == self.stop:
                raise ChangedSlot(pointer.offset, size)
            loans.add((label, pointer.offset, size))

        reg = 0
        for param in fn["params"]:
            mode, index = param["mode"], param["local"]
            if mode == "Ghost":
                continue
            ty = fn["locals"][index]["ty"]
            if isinstance(ty, dict) and "Slice" in ty:
                if mode == "RefMut":
                    desc = regs[reg].offset
                    size = stack_read(self.t, regs, desc+8, 64).literal
                    require(isinstance(size, int), "unbounded mutable slice")
                    add(stack_read(self.t, regs, desc, 64), size, f"X{reg} mutable slice")
                else:
                    require(mode == "Ref", "unexpected slice ABI")
                reg += 1
            else:
                layout = abi_layout(self.core, ty)
                if mode == "RefMut" or mode == "Value" and layout.size > 16:
                    add(regs[reg], layout.size, f"X{reg} writable object")
                reg += 1 if mode != "Value" or layout.size > 16 else (layout.size+7)//8
        result = abi_layout(self.core, fn["ret"])
        if result.size > 16:
            add(regs[8], result.size, "X8 indirect result")
        if cache:
            for r in (3, 4):
                add(regs[r], 2, f"X{r} literal cache")
        return super().invoke(dest, regs, get)


def unit_steps(image, core, names, base, raw, stop=None):
    t = Terms()
    t.concrete_stack = True
    observer = UnitObserver(core, image, t, names, base, raw, stop)
    paths, excluded = execute(raw, {}, t, boolean(True), 1, True, base, image, calls=observer)
    require(paths and not excluded, f"incomplete fixture execution: {excluded}")
    total, _ = t.outcomes(paths, 1)
    return observer, closed_theorem(t, f"complete{base}", total)


def observe_guard_units(image, core, request, changed=False):
    """Observe the requested Core executions and the stop reached by the X8 edit."""
    names = {"::".join(fn["name"][k] for k in ("module", "name")) for fn in core["fns"]}
    if changed:
        header, raw = request.split(b"\n", 1)
        start, pc = json.loads(header)
        try:
            unit_steps(image, core, names, start, raw, (pc, "X8 indirect result"))
        except ChangedSlot as stop:
            return stop.args
        raise ValueError("missing hidden-return control")

    observations = []
    entries = image.core_entries(core)
    for fid, start in json.loads(request):
        base, raw = entries[fid]
        require(start == base, "fixture starts at another PC")
        trace, whole = unit_steps(image, core, names, base, raw)
        calls = [[pc, dest, trace.entries[dest][0] if dest != trace.cache_entry else trace.cache_symbol,
                  trace.visits[pc, dest], sorted(loans)] for (pc, dest), loans in sorted(trace.loans.items())]
        observations.append([base, trace.steps, calls, whole])
    return observations


def literal_observations(image, core):
    """Expose registers and stack cells before each transfer to the fixture proof generator."""
    from core_closed import execute
    from core_expr import Term, Terms, boolean
    from core_stack import PointerByte, StackPointer

    class StackTrace(FixtureDomains):
        def invoke(self, dest, regs, get):
            def slot(value):
                return value.offset if isinstance(value, StackPointer) else None

            def cell(byte):
                if isinstance(byte, Term):
                    return byte.literal
                if isinstance(byte, PointerByte) and isinstance(byte.value, StackPointer):
                    return [byte.value.offset, byte.index]
                return False

            cached = dest == self.cache_entry
            self.frames.append(dict(pc=self.site(dest), target=dest, cache=cached,
                                    callee=self.cache_symbol if cached else self.entries[dest][0],
                                    pointers=[slot(regs.get(i)) for i in range(9)],
                                    x1=getattr(regs.get(1), "literal", None),
                                    cells=[cell(v) for v in regs[-3]]))
            return super().invoke(dest, regs, get)

    names = {'::'.join(fn['name'][k] for k in ('module', 'name')) for fn in core['fns']}
    frames, bodies = [], bytearray()
    for fid, (pc, body) in image.core_entries(core).items():
        fn = core['fns'][fid]
        if fn['name']['module'] != 'literal' or not fn['test']:
            continue
        terms = Terms()
        terms.concrete_stack = True
        trace = StackTrace(core, image, terms, names, pc, body)
        trace.frames = []
        paths, excluded = execute(body, {}, terms, boolean(True), 1, True, pc, image, calls=trace)
        bodies.extend(body)
        frames.append(dict(fid=fid, start=pc, end=len(bodies), paths=len(paths), excluded=len(excluded),
                           frames=trace.frames, **{k: fn[k] for k in ('name','ret','params','requires','effects')}))
    imports, probes = linkage(image)
    return dict(entries=frames, starts=sorted(image.starts), imports=sorted(imports),
                exits=sorted(p for p, n in imports.items() if n in ('_exit', '___stack_chk_fail')),
                probes=sorted(probes)), bodies


def literal_fixtures(image, core, out, *, domains, guard, parse, formatter, crc, control, utf8, vector=None, scalar=None):
    """Provide the linked observations, then replay each generated module independently."""
    doc, bodies = literal_observations(image, core)
    inputs = [domains, guard, parse, formatter, crc, HERE / 'literal_fixture_progress.lean.inc',
              HERE / 'fixture_progress/Module.lean.inc']
    raw = run_checker("release/fixture_progress", [], [encoded(doc), bodies, image.data], trailing=inputs)
    report, modules = json.loads(raw)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    imports = [out, domains, guard/'normal', guard/'reload', guard/'units', parse, parse/'arguments', formatter,
               *(formatter/f'cache{i}' for i in range(4)), crc, control, utf8, vector or utf8/'vector', scalar or utf8/'scalar']
    search = [entry.resolve() for entry in imports]
    for name, source in modules:
        compile_module(out, name, source, search)
    write_json(out / 'literal-fixture-progress.json', report)
    return report


TEXT_FIXTURE = "text::owns_validated_bytes_and_preserves_failures"


def text_observations(image, core, *, visit=None):
    """Observe the two closed routines through the independent ARM evaluator."""
    from core_closed import abi_layout, closed_theorem, execute
    from core_expr import Term, Terms, boolean, num
    from core_stack import StackPointer, stack_read
    from package_closed import closed_text

    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (core["fns"][i], pc, raw)
               for i, (pc, raw) in image.core_entries(core).items()}
    short, base, raw = entries["payload::byte_and_string_payloads"]
    writer, write, _ = entries["text::write"]
    validator, utf, _ = entries["simdutf8::valid_utf8"]
    _, start, code = entries[TEXT_FIXTURE]

    def signature(fn):
        return dict(modes=[a["mode"] for a in fn["params"]], ret=fn["ret"], requires=fn["requires"], effects=fn["effects"])

    def integer(x):
        return x.literal if isinstance(x, Term) else None

    def pointer(x):
        require(isinstance(x, StackPointer), "non-private stack reference")
        return x.offset

    def initialized(cells):
        return all(isinstance(x, Term) and x.width == 8 for x in cells)

    def project(mode, observations, body):
        return json.loads(run_checker("release/text_loans", [mode], [encoded(observations), body]))

    terms = Terms()
    terms.concrete_stack = True
    if visit is not None:
        # Reachability is checked by executing the inverted branch, without
        # imposing the original guard shape on the modified instruction.
        class Witness(PackageCalls):
            hits = 0

            def step(self, word, regs, get, put):
                Witness.hits += int(word == visit)
                return super().step(word, regs, get, put)
        execute(raw, {}, terms, boolean(True), 1, True, base, image, calls=Witness(core, image, terms, entries))
        return Witness.hits

    types = [writer["locals"][arg["local"]]["ty"] for arg in writer["params"]]
    abi = dict(base=base, utf=utf, short=signature(short), writer=signature(writer), validator=signature(validator),
               types=types, size=abi_layout(core, types[-1]).size if types else None)
    spec = project("--setup", abi, raw)
    sites, declarations, seen = {}, [], []

    class TextCalls(PackageCalls):
        def step(self, word, regs, get, put):
            self.word = word
            return super().step(word, regs, get, put)

        def invoke(self, dest, regs, get):
            pc = dest - 4*signed(self.word % 2**26, 26)
            desc = pointer(regs[0])
            data = pointer(stack_read(self.t, regs, desc, 64))
            size = integer(stack_read(self.t, regs, desc+8, 64))
            begin, arg = integer(get(1, 64)), integer(get(2, 64))
            cells = regs[-3]
            obs = dict(base=start, utf=utf, write=write, pc=pc, word=self.word, dest=dest, descriptor=desc, data=data,
                       frame=len(cells), bytes=size, start=begin, arg=arg)
            if dest == utf:
                obs["octets"] = [integer(b) for b in cells[data+begin:data+arg]] if None not in (begin, arg) else []
            elif dest == write:
                obj = pointer(regs[3])
                prefix = cells[obj:obj+65535]
                valid = len(prefix) == 65535 and initialized(prefix)
                obs.update(text=obj, initialized=valid, octets=[integer(b) for b in prefix[:2]],
                           output=size is not None and initialized(cells[data:data+size]),
                           used=integer(stack_read(self.t, regs, obj+65536, 64)) if valid else None)
            row = project("--loan", obs, code)
            require(sites.setdefault(pc, row) == row, "unresolved Text handoff")
            guard = super().invoke(dest, regs, get)
            declarations.append(closed_theorem(self.t, f"arguments{pc}", guard))
            if dest == utf:
                regs[0] = num(int(row["returns"]), 64)
            return guard

    class ShortCalls(PackageCalls):
        def step(self, word, regs, get, put):
            if word == spec["compare"]:
                seen.append((get(8, 64), get(11, 64)))
            require(word != spec["word"], "short buffer reached UTF-8 validation")
            return super().step(word, regs, get, put)

    text, proof = closed_text(image, core, entries.keys(), TextCalls, release=True)
    require(not text["excluded_paths"], "incomplete closed Text proof")
    declarations.append(proof)
    paths, bad = execute(raw, {}, terms, boolean(True), 1, True, base, image,
                         calls=ShortCalls(core, image, terms, entries.keys()))
    require(paths and not bad and seen, "unaccounted short fixture path")
    total, _ = terms.outcomes(paths, 1)
    declarations.append(closed_theorem(terms, "shortReturns", total))
    for i, (length, left) in enumerate(seen):
        declarations.append(closed_theorem(terms, f"shortCompared{i}", terms.op(length, ">", left)))
    spec["site"]["unsigned_length_and_room"] = sorted({(integer(n), integer(r)) for n, r in seen})
    return [*sites.values(), spec["site"]], declarations, (base, raw), (start, code, write, utf), spec["word"]


def text_domains(image, core, out):
    from copy import copy
    from core_closed import FORMAL
    from macho import annotate

    sites, proof, (base, raw), (pc, body, write, utf), forbidden = text_observations(image, core)
    imports, probes = linkage(image)
    code = words(raw)
    depths, _ = annotate(base, code, set(image.starts), imports, probes)
    memcpy, = (dest for dest, name in imports.items() if name == "_memcpy")
    obs = dict(starts=list(image.starts), imports=sorted(imports), probes=sorted(probes),
               stops=sorted(k for k, v in imports.items() if v in ("_exit", "___stack_chk_fail")),
               short=[base, code, depths], text=[pc, int.from_bytes(body[176:180], "little"), memcpy, write, utf],
               declarations=proof, sites=sites)
    templates = [HERE / "text_loans" / (name + ".lean.inc") for name in ("control", "validator", "write", "memory")]
    packet = run_checker("release/text_loans", [], [encoded(obs)], trailing=templates)
    header, source = packet.split(b"\n", 1)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "TextFixtureDomains.lean").write_bytes(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(FORMAL / ".lake/build/lib/lean")]))
    for name in ("Flow", "TextCopy", "TextObject", "TextFixtureDomains"):
        root = out if name == "TextFixtureDomains" else HERE.parent
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", root, "-o", out / (name + ".olean"),
                        root / (name + ".lean")], cwd=FORMAL, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=FORMAL, env=env, check=True)

    checks = dict(report=json.loads(header), offset=image.text.offset, addr=image.text.addr)
    edits = json.loads(run_checker("release/text_loans", ["--edits"], [encoded(checks), image.data]))

    def altered(edit):
        at = edit["offset"]
        other = copy(image)
        other.data = image.data[:at] + edit["word"].to_bytes(4, "little") + image.data[at+4:]
        return other

    checks["diagnostics"] = []
    for edit in edits[:-1]:
        try:
            text_observations(altered(edit), core)
        except ValueError as err:
            checks["diagnostics"].append(str(err))
        else:
            raise ValueError("fixture mutation survived")
    checks["visited"] = text_observations(altered(edits[-1]), core, visit=forbidden)
    report = json.loads(run_checker("release/text_loans", ["--final"], [encoded(checks), image.data, source]))
    write_json(out / "domains.json", report)
    return report


def text_progress(image, core, out, *, empty, bulk, utf8, control, guards, vector=None, scalar=None):
    """Forward linked observations and replay the resulting termination proof."""
    from core_closed import FORMAL
    from release.acyclic_progress import successor_graph
    named = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): entry
             for i, entry in image.core_entries(core).items()}
    pc, body = named["text::owns_validated_bytes_and_preserves_failures"]
    imports, probes = linkage(image)
    doc = dict(start=pc, utf=named["simdutf8::valid_utf8"][0], write=named["text::write"][0],
               graph=successor_graph(image, pc, body), imports=sorted(imports), probes=sorted(probes),
               exits=sorted(p for p, name in imports.items() if name in ("_exit", "___stack_chk_fail")))
    inputs = [empty, bulk, utf8, guards, HERE / "text_fixture_progress.lean.inc", HERE / "fixture_progress/Text.lean.inc"]
    raw = run_checker("release/fixture_progress", ["--text"], [encoded(doc), body, image.data], trailing=inputs)
    report, source = json.loads(raw)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    imports = [out, empty, bulk, utf8, vector or utf8/"vector", scalar or utf8/"scalar", control,
               guards/"normal", guards/"reload", guards/"text", guards/"text/object", guards/"text/domains",
               guards/"final", FORMAL/".lake/build/lib/lean"]
    compile_module(out, "TextFixtureProgress", source, [p.resolve() for p in imports])
    report["olean_sha256"] = sha((out / "TextFixtureProgress.olean").read_bytes())
    write_json(out / "text-fixture-progress.json", report)
    return report


def check_closed_calls(image, core, out):
    from core_binding import encoded, run_checker
    from core_closed import CASES, execute
    from core_expr import Terms, boolean
    from package_closed import NAMES, reject_bad_loans
    from release.normal_effects import qualified

    selected = CASES | NAMES
    entries = image.core_entries(core)
    names = {i: qualified(core["fns"][i]) for i in entries}
    targets = {pc: image.function(pc)[0] for pc in image.starts}
    targets.update({pc: names[i] for i, (pc, _) in entries.items()})
    fixtures, code = [], bytearray()
    for fid, (base, body) in entries.items():
        if names[fid] not in selected:
            continue
        fn = core["fns"][fid]
        terms = Terms()
        terms.concrete_stack = True
        calls = FixtureDomains(core, image, terms, set(names.values()), base, body)
        paths, excluded = execute(body, {}, terms, boolean(True), 1, True, base, image, calls=calls)
        total, _ = terms.outcomes(paths, 1)
        observed = []
        for (word, dest), guards in calls.calls.items():
            claim = boolean(True)
            for guard in guards:
                claim = terms.both(claim, guard)
            observed.append([word, dest, claim.name])
        code.extend(body)
        fixtures.append([names[fid], base, len(code), fid, fn["ret"], fn["effects"], fn["params"],
                         fn["requires"], len(paths), len(excluded), total.name, list(terms.vars.items()),
                         [[v.name, v.width, expr] for v, expr in terms.lines], observed])
    doc = dict(selected=sorted(selected), fixtures=fixtures,
               targets=[[pc, name, pc in image.starts] for pc, name in sorted(targets.items())],
               controls=reject_bad_loans(image, core, literals_only=True))
    report, source = json.loads(run_checker("release/closed_calls", [], [encoded(doc), code]))
    release_lean(out.resolve(), "FixtureDomains", source)
    report.update(image_sha256=sha(image.data), source_sha256=sha((out/"FixtureDomains.lean").read_bytes()))
    write_json(out/"domains.json", report)
    return report


def compose_results(image, core, checked, out):
    """Publish the two complete site inventories bound to the native digest report."""
    calls, imports, report = transfer_observations("compose", image, core, checked)
    out.mkdir(parents=True, exist_ok=True)
    write_json(out / "calls.json", calls)
    write_json(out / "imports.json", imports)
    return report


def index_replays(imagefile, corefile, manifest, out):
    """Run the same snapshot, source and site readers as the standalone index."""
    from core_binding import _tools
    env = _tools("image", "core_tables", "release/string_evidence", "release/revision", "release/guard_inventory")
    result = subprocess.run(
        ["bash", HERE / "composition_index.sh", imagefile, corefile, manifest, out],
        capture_output=True, env=dict(env, PYTHON=sys.executable))
    if result.returncode:
        raise ValueError(result.stderr.decode().strip() or "invalid composition index")
    return json.loads(result.stdout)


if __name__ == "__main__" and sys.argv[1:2] == ["--index-guards"]:
    folder, base = map(Path, sys.argv[2:])
    files = json.loads((folder / "refs").read_bytes())
    protection = files["protected_guards"]
    folders = {k: (base / ref["file"]).resolve().parent for k, ref in protection.items()}
    reports = json.loads((folder / "guard-reports").read_bytes())
    control = (base / files["bounds"]["file"]).resolve().parent
    image = Image(folder / "image")
    core = json.loads((folder / "core").read_bytes())
    names, _, imports, _ = inventory(image, core)
    checked = json.loads((folder / "checks").read_bytes())
    guards = join_guards(image, core, checked["guards"], names, imports.values(),
                         reports, folders, protection["normal"]["sha256"], control,
                         folder / "ready/protected-guards")
    sys.stdout.buffer.write(encoded(guards))
    sys.exit(0)


def run(args, stage):
    before = rules()
    source = args.library / "source"
    ofuda, artifact = snapshot_source(stage / "source", source / "norito.ofuda", source / "norito.core")
    core, build = linked_build(stage / "build", args.compiler, ofuda, artifact, package=args.package,
                               release=True, candidate=args.library / "build/library.dylib")
    build["lowering"] = "release"
    write_json(stage / "build/build.json", build)
    imagefile = stage / "build/library.dylib"
    corefile = stage / "build/library.core.json"
    image = Image(imagefile)
    replay = args.replay

    def source_replay():
        with (stage / "source-replay.log").open("wb") as log:
            command([args.kamotsu, "--message-format", "json", "--package", args.package, "verify", ofuda, artifact, *args.review_flags], cwd=ROOT,
                    stdout=log, stderr=log, env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")))

    def readers():
        check_containers(image, core, stage / "containers", {"simdutf8::valid_utf8"},
                         replay / "containers/reader-domains/domains.json" if replay else None)
        return json.loads((stage / "containers/reader-domains/domains.json").read_bytes())

    with ThreadPoolExecutor(max_workers=3) as pool:
        certificate = pool.submit(source_replay)
        work = {
            "guards": pool.submit(failure_flow, "canaries", image, stage / "guards"),
            "sha": pool.submit(sha_loans, "loans", image, core, stage / "sha"),
            "bounds": pool.submit(execution_bounds, image, core, stage / "bounds",
                                  replay / "bounds/bounds.json" if replay else None),
            "fixtures": pool.submit(check_closed_calls, image, core, stage / "fixtures"),
            "readers": pool.submit(readers),
            "frame_fixtures": pool.submit(frame_progress, "domains", imagefile, corefile, stage / "frame-fixtures",
                                          replay=replay / "frame-fixtures/fixture-domains.json" if replay else None),
            "crc": pool.submit(checksum_domains, imagefile, corefile, stage / "crc", replay / "crc" if replay else None),
            "forward": pool.submit(forward_domains, imagefile, corefile, stage / "forward",
                                   replay / "forward/domains.json" if replay else None),
            "frame": pool.submit(frame_progress, "public", image, core, stage / "frame", replay=replay / "frame" if replay else None),
            "literal": pool.submit(literal_replay, "domains", image, core, stage / "literal",
                                   replay=replay / "literal" if replay else None),
            "text": pool.submit(utf8_release, image, core, stage / "text", mode="imports"),
            "text_fixtures": pool.submit(text_domains, image, core, stage / "text-fixtures"),
            "memory": pool.submit(memory_domains, imagefile, corefile, stage / "memory",
                                  replay / "memory/memory-domains.json" if replay else None),
            "sha_final": pool.submit(sha_loans, "domains", image, core, stage / "sha-final"),
            "sha_loops": pool.submit(sha_ranks, "loops", image, core, stage / "sha-loops"),
        }
        certificate.result()
        checked = {name: task.result() for name, task in work.items()}
    checked["probes"] = return_stage("probes", image, checked["guards"], stage / "probes")
    report = compose_results(image, core, checked, stage)
    report["source_binding"] = bind_source(image, corefile.read_bytes(), artifact.read_bytes(), ofuda.read_bytes(),
                                            (stage / "source-replay.log").read_bytes())
    require(report["image_sha256"] == build["image_sha256"], "proofs differ from linked build")
    require(rules() == before, "proof sources changed during interprocedural verification")
    write_json(stage / "verification-sources.json", before)
    report.update(build=build, source_obligations=json.loads(ofuda.read_bytes())["summary"],
                  rules_sha256=sha(json.dumps(before, sort_keys=True).encode()))
    return report


if __name__ == "__main__" and sys.argv[1:2] == ["--guard-unit-traces"]:
    parser = argparse.ArgumentParser(description="Observe closed Unit executions on the independent Core evaluator")
    parser.add_argument("image", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("request", type=Path)
    parser.add_argument("--changed", action="store_true")
    args = parser.parse_args(sys.argv[2:])
    observations = observe_guard_units(Image(args.image), json.loads(args.core.read_bytes()),
                                       args.request.read_bytes(), args.changed)
    sys.stdout.buffer.write(encoded(observations))
    sys.exit(0)


if __name__ == "__main__" and sys.argv[1:2] == ["--text-fixtures"]:
    parser = argparse.ArgumentParser(prog="text_fixture_progress.sh", description="Replay closed Text fixtures.")
    parser.add_argument("--domains-only", action="store_true", help="check the closed call sites")
    for field in ("image", "core", "out"):
        parser.add_argument(field, type=Path)
    for field in ("empty", "bulk", "utf8", "control", "guards"):
        parser.add_argument(field, type=Path, nargs="?")
    parser.add_argument("--vector", type=Path)
    parser.add_argument("--scalar", type=Path)
    a = parser.parse_args(sys.argv[2:])
    dependencies = (a.empty, a.bulk, a.utf8, a.control, a.guards)
    if a.domains_only:
        if any(dependencies) or a.vector or a.scalar:
            parser.error("--domains-only takes only the linked image, Core and output directory")
        result = text_domains(Image(a.image), json.loads(a.core.read_bytes()), a.out)
        print(f"Accepted {len(result['sites'])} Text fixture call-site verdicts")
    else:
        if not all(dependencies):
            parser.error("progress requires empty, bulk, utf8, control and guards")
        result = text_progress(Image(a.image), json.loads(a.core.read_bytes()), a.out, empty=a.empty, bulk=a.bulk,
                               utf8=a.utf8, control=a.control, guards=a.guards, vector=a.vector, scalar=a.scalar)
        print(result["whole_instruction_bound"])
    sys.exit(0)


if __name__ == "__main__" and sys.argv[1:2] == ["--literal-fixtures"]:
    cli = argparse.ArgumentParser(prog="literal_fixture_progress.sh", description="Replay native literal fixture returns.")
    for arg in ("image", "core", "out", "domains", "guard", "parse", "formatter", "crc", "control", "utf8"):
        cli.add_argument(arg, type=Path)
    for arg in ("vector", "scalar"):
        cli.add_argument("--" + arg, type=Path)
    opts = vars(cli.parse_args(sys.argv[2:]))
    report = literal_fixtures(Image(opts.pop("image")), json.loads(opts.pop("core").read_bytes()), **opts)
    print(list(report["entries"]))
    sys.exit(0)


if __name__ == "__main__" and sys.argv[1:2] == ["--control-observations"]:
    # Replay the generated counterexamples through the same domain checkers
    # as a normal release. The Makoto driver checks all refusal reasons.
    imagefile, corefile, folder = map(Path, sys.argv[2:])
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())

    def read(name):
        return json.loads((folder / name).read_bytes())

    def observe(key, fn, *args):
        try:
            fn(*args)
            observations[key] = None
        except ValueError as error:
            observations[key] = str(error)

    observations = {}
    refs = read("manifest")
    original = read("original")
    observe("original", collect, image, core, original)
    for path in sorted(folder.glob("site[0-9]")):
        observe(path.name, collect, image, core, read(path.name))
    for path in sorted(folder.glob("index[0-9]")):
        observe(path.name, index_replays, imagefile, corefile, path, folder)
    for label, filename in (("index3", "other-core.json"), ("index4", "other-contract.json")):
        observe(label, index_replays, imagefile, folder / filename, folder / "manifest", folder)
    if "protected_guards" in refs:
        protected = refs["protected_guards"]
        folders = {key: Path(row["file"]).resolve().parent for key, row in protected.items()}
        names, _, external, _ = inventory(image, core)
        failures = {pc: row for pc, row in external.items() if row["callee"] == "___stack_chk_fail"}
        for path in sorted(folder.glob("guard[0-9]")):
            observe(path.name, guard_packet, image, core, original["guards"], names, failures,
                    read(path.name), folders, protected["normal"]["sha256"])
        deps = [folder, folders["linked"], folders["flow"], folders["reload"],
                Path(refs["bounds"]["file"]).resolve().parent, PIN / ".lake/build/lib/lean"]
        observe("wrong", compile_module, folder, "WrongGuardFailureWord", (folder / "wrong.lean").read_text(), deps)
    write_json(folder / "observations", observations)
    sys.exit(0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--index-replays", type=Path, help="index completed proof reports in a path-and-digest manifest")
    mode.add_argument("--library", type=Path, help="proof directory containing source/ and build/")
    mode.add_argument("--closed", action="store_true", help="verify only closed Unit fixture calls")
    mode.add_argument("--forward", action="store_true", help="verify only public writer call domains")
    parser.add_argument("--image", type=Path, help="linked Mach-O for a domain index")
    parser.add_argument("--core", type=Path, help="Core JSON for that linked image")
    parser.add_argument("--package", type=Path, default=PACKAGE, help="Norito checkout used for the source certificate")
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--replay", type=Path, help="regenerate site goals and replay archived solver refutations")
    args = parse_source_verification(parser)
    for name, value in vars(args).copy().items():
        if isinstance(value, Path):
            setattr(args, name, value.resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    if args.closed:
        if not args.image or not args.core or args.review_flags or args.replay:
            parser.error("--closed requires --image and --core and regenerates all fixture goals")
        report = check_closed_calls(Image(args.image), json.loads(args.core.read_bytes()), args.out)
        print(f"Accepted callee domains at {len(report['sites'])} reachable fixture call sites")
        sys.exit(0)
    if args.forward:
        if not args.image or not args.core or args.review_flags:
            parser.error("--forward requires --image and --core and does not run source verification")
        report = forward_domains(args.image, args.core, args.out, args.replay)
        print("Verified writer call domains:", len(report["sites"]))
        sys.exit(0)
    if args.index_replays:
        if not args.image or not args.core or args.replay:
            parser.error("--index-replays requires --image and --core; --replay is for fresh proofs")
        report = index_replays(args.image, args.core, args.index_replays, args.out)
    else:
        if args.image or args.core:
            parser.error("--image and --core require --index-replays, --closed or --forward")
        with tempfile.TemporaryDirectory(dir=args.out, prefix=".checking-") as temporary:
            stage = Path(temporary) / "proofs"
            stage.mkdir()
            report = run(args, stage)
            archive = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
            report["proof_directory"] = archive.name
            write_json(stage / "composition.json", report)
            stage.replace(archive)
            write_json(args.out / "composition.json", report)
    print(f"Checked call-site evidence for {report['internal_transfers_with_evidence']} of "
          f"{report['internal_transfers']} linked internal transfers")
