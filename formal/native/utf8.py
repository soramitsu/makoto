"""Check the ARM64 Norito UTF-8 decoder on the linked library image.

The vector block interpreter uses independent symbolic byte lanes. Finite
scalar classifications are checked exhaustively at each control cutpoint.
"""
import argparse
import json
from pathlib import Path
import struct
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_binding import core_check, digest as sha, encoded, linked_entries, run_checker
from macho import Image, linkage


class VerificationError(ValueError):
    pass


def require(condition, text):
    if not condition:
        raise VerificationError(text)


class Routine:
    def __init__(self, address, code):
        self.base = address
        self.words = struct.unpack("<" + "I" * (len(code)//4), code)
        self.seen = set()

    def get(self, pc):
        require(pc % 4 == 0 and 0 <= pc < 4*len(self.words), "invalid UTF-8 program counter")
        self.seen.add(pc)
        return self.words[pc//4]

    def fixed(self, pc, words):
        # These are audited straight-line ABI, branch or pointer operations.
        # Arithmetic/data decisions are checked separately by interpretation.
        for i,w in enumerate(words):
            require(self.get(pc+4*i)==w, f"unexpected instruction at +0x{pc+4*i:x}")


def observer(image, core, mode):
    try:
        entries = linked_entries(image, core, "utf8_machine")
        if mode == "scalar":
            return run_checker("utf8_machine", ["scalar"], [entries])
        links = run_checker("image", ["linkage"], [image.data])
        layout = "checked" if mode == "checked" else "release"
        request = run_checker("utf8_machine", [layout + "-text"], [entries])
        tables = run_checker("image", ["text"], [image.data, request])
        return run_checker("utf8_machine", [mode], [entries, links, tables])
    except ValueError as error:
        raise VerificationError(str(error)) from error


def run(image, core, *, release=False):
    return json.loads(observer(image, core, "release" if release else "checked"))


PUBLIC = "simdutf8::valid_utf8"
PRIVATE = "simdutf8::utf8_words"
RELEASE = Path(__file__).resolve().parent / "release"


def observe_text(image, core, out, entries):
    """Observe the linked calls with the separate Core, copy and SIMD interpreters."""
    from macho import annotate, checked_worker, words

    imports, probes = linkage(image)
    routines = []
    for name in ("text::empty", "text::assign", "text::copy", PUBLIC, PRIVATE,
                 "simdutf8::utf8_block", "payload::valid_utf8"):
        base, body = entries[name]
        code = words(body)
        depths = []
        if name in (PUBLIC, PRIVATE):
            depths, _ = annotate(base, code, set(image.starts), imports, probes)
        routines.append([base, code, depths])
    observed = dict(routines=routines, starts=list(image.starts),
                    imports=list(imports.items()), probes=sorted(probes))
    models = [RELEASE / "text_imports.lean.inc"]
    models.extend(RELEASE / "text_calls" / (key + ".lean.inc")
                  for key in ("constructor", "dispatch", "setup", "changed", "tail", "roots", "marshal"))
    raw = run_checker("release/text_calls", [], [encoded(observed)], trailing=models)
    header, source = raw.split(b"\n", 1)
    copies = out / "copy"
    copies.mkdir(exist_ok=True)
    copy_result = checked_worker("copy_proof", image, core, copies)
    obj = checked_worker("optimized", image, core, out / "object")
    semantics = {**obj, **run(image, core, release=True), "text::copy": copy_result}
    return encoded([source.decode(), json.loads(header)]), semantics


def observed_progress(phase, image, core, out, public, vector, scalar):
    from macho import words

    def proof(label, data, *models):
        files = [RELEASE / (name + ".lean.inc") for name in (*models, "utf8_bounds/" + label)]
        return run_checker("release/utf8_bounds", [label], [encoded(data)], trailing=files)

    def report(folder, name):
        return json.loads((folder / name).read_bytes())

    names = ["::".join(f["name"][k] for k in ("module", "name")) for f in core["fns"]]
    entries = {names[i]: routine for i, routine in image.core_entries(core).items()}
    require(len(set(names)) == len(names), "ambiguous release entry")
    base, body = entries[PUBLIC]
    facts = dict(phase=phase)
    parts = []
    if phase == "imports":
        packet, facts["semantics"] = observe_text(image, core, out, entries)
        parts.append(encoded(core))
    elif phase == "scalar":
        witness = json.loads(observer(image, core, "scalar"))
        packet = proof(phase, dict(base=base, code=words(body[0x220:0x430]), mutation=witness))
        parts.append((RELEASE / "utf8_progress_scalar.lean.inc").read_bytes())
    else:
        memcpy, = [p for p, symbol in linkage(image)[0].items() if symbol == "_memcpy"]
        observed = dict(base=base, code=words(body), memcpy=memcpy)
        if phase == "complete":
            wrap, payload = entries["payload::valid_utf8"]
            run_checker("utf8_machine", ["high"], [body[0x1e8:0x204]])
            facts.update(vector=report(vector, "utf8-progress.json"), scalar=report(scalar, "utf8-scalar-progress.json"))
            packet = proof(phase, dict(observed, wrapper=wrap, payload=words(payload), **facts),
                           "utf8_progress_complete")
        else:
            facts["semantics"] = run(image, core, release=True)
            packet = proof("vector", observed, "text_imports", "utf8_progress")
            if phase == "vector":
                parts.append((RELEASE.parent / "Flow.lean").read_bytes())
            else:
                facts.update(reference=base, public=report(public, "utf8-complete.json"))
                start, raw = entries[PRIVATE]
                parts.extend([(RELEASE / "utf8_words.lean.inc").read_bytes(), raw,
                              (vector / "Utf8Progress.lean").read_bytes(), (scalar / "Utf8ScalarModel.lean").read_bytes(),
                              (RELEASE / "utf8_progress_scalar.lean.inc").read_bytes(), json.loads(packet)[0].encode()])
                code = words(raw)
                packet = proof(phase, dict(base=start, code=code, memcpy=memcpy))
                load, = [i for i, w in enumerate(code) if w == 0xad400420]
                stop = json.loads(packet)[-1]["mutation"]["pc"] - start
                run_checker("utf8_machine", ["high-private"], [raw[load * 4:stop]])
    return json.loads(run_checker("release/utf8_bounds", ["archive"], [encoded(facts), packet, image.data, *parts]))


def release_proof(image, core, out, *, mode="complete", utf8=None, vector=None, scalar=None, checked_inputs=False):
    """Compile the native plan in dependency order and publish only after rechecking each module."""
    from core_binding import compile_module, compile_guard_module

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    public = Path(utf8).resolve() if utf8 else out
    vector, scalar = (vector or public / "vector").resolve(), (scalar or public / "scalar").resolve()
    if mode == "complete":
        release_proof(image, core, vector, mode="vector")
        release_proof(image, core, scalar, mode="scalar")
    plan = observed_progress(mode, image, core, out, public, vector, scalar)
    if mode == "imports":
        compile_guard_module(RELEASE.parent / "Flow.lean", out)
    def compile_unit(unit):
        name, source = unit
        if mode in ("complete", "words"):
            compile_module(out, name, source, [out, vector, scalar])
        else:
            path = out / (name + ".lean")
            if mode == "scalar" and checked_inputs and name != "Utf8ScalarProgress":
                require(path.read_bytes() == source.encode() and path.with_suffix(".olean").is_file(),
                        f"missing or stale checked scalar input: {path.name}")
            else:
                path.write_text(source)
                compile_guard_module(path, out)

    if mode in ("scalar", "words"):
        # The rows share only the model and code. Join after every row has replayed.
        from concurrent.futures import ThreadPoolExecutor
        model, data, *rows, endpoint = plan["modules"]
        compile_unit(model)
        compile_unit(data)
        with ThreadPoolExecutor(max_workers=4 if mode == "scalar" else 2) as pool:
            list(pool.map(compile_unit, rows))
        compile_unit(endpoint)
    else:
        for unit in plan["modules"]:
            compile_unit(unit)
    if mode == "complete":
        (out / "Utf8Complete-axioms.log").replace(out / "axiom-audit.log")
    write_json(out / plan["filename"], plan["report"])
    return plan["report"]


def progress_cli(args):
    p = argparse.ArgumentParser(prog="utf8_progress.sh", description="Replay linked Text and UTF-8 progress certificates.")
    p.add_argument("--mode", choices=("vector", "scalar", "complete", "words", "imports"), default="vector")
    for key in ("image", "core", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    for key in ("utf8", "vector", "scalar"):
        p.add_argument("--" + key, type=Path)
    a = p.parse_args(args)
    if a.mode == "words" and not a.utf8:
        p.error("--mode words requires --utf8")
    if a.mode != "words" and any((a.utf8, a.vector, a.scalar)):
        p.error("--utf8, --vector and --scalar apply only to --mode words")
    report = release_proof(Image(a.image), json.loads(a.core.read_bytes()), a.out, mode=a.mode,
                           utf8=a.utf8, vector=a.vector, scalar=a.scalar)
    if a.mode == "imports":
        print(f'Checked {len(report["memory_sites"])} memory and {len(report["internal_sites"])} internal transfer sites')
    elif a.mode == "words":
        keys = ("image_sha256", "name", "start", "machine_sha256", "words", "reachable_semantics_words",
                "scalar_states", "vector_rows", "scalar_maximum", "linear_bound", "domain", "mutation", "proof_sha256")
        print({key: report[key] for key in keys})
    elif a.mode == "complete":
        print(report["main_instruction_bound"])
    elif a.mode == "scalar":
        print(f"Checked {report['checked_states']} states with at most {report['scalar_linear']['maximum']} nonempty-tail instructions")
    else:
        print(report["checked_control_points"], "UTF control points")


def path_checker(mode, *inputs, models=()):
    return run_checker("release/utf8_paths", [mode], inputs, trailing=models)


def observe_block(core):
    """Run the independent Core interpreter before introducing lane predicates."""
    from core_expr import Terms
    from core_source import Core, inputs

    fid, = [i for i, fn in enumerate(core["fns"])
            if fn["name"] == {"module": "simdutf8", "name": "utf8_block"}]
    terms = Terms()
    args, regs, domain = inputs(core, core["fns"][fid], terms)
    source = Core(core, terms)
    returns, result = terms.outcomes(source.run(fid, args, domain), 1)
    return encoded(dict(current=regs[0].name, previous=regs[1].name, binders=terms.binders(),
                        lines=[[term.name, term.width, rhs] for term, rhs in terms.lines],
                        returns=returns.name, unfinished=source.unfinished.name, result=result.name))


def source_utf8(core, directory):
    """Check both Lean modules and independently replay the reflected LRAT."""
    import os
    import subprocess
    from core_binding import replay
    from macho import PIN

    directory = directory.resolve()
    name = "Utf8SourceBlock"
    source = directory / (name + ".lean")
    source.write_bytes(path_checker("lanes", observe_block(core), models=[RELEASE.parent/"core_axioms.lean.inc"]))
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=PIN, text=True).strip())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), str(PIN/".lake/build/lib/lean")]),
               MAKOTO_CORE_LRAT_DIR=str(directory), MAKOTO_CORE_CADICAL=str(prefix/"bin/cadical"))
    subprocess.run(["lake", "build", "--wfail", "Makoto.Utf8Pairs"], cwd=PIN, check=True)
    path = directory/"audit/Norito/Utf8Machine.olean"
    path.parent.mkdir(parents=True, exist_ok=True)

    def lean(*args):
        subprocess.run(["lake", "env", *args], cwd=PIN, env=env, check=True)

    lean("lean", "-DwarningAsError=true", "-o", path, "audit/Norito/Utf8Machine.lean")
    lean("leanchecker", "audit.Norito.Utf8Machine")
    lean("lean", f"-Dsat.solver={RELEASE.parent/'core_lrat.sh'}", "-DwarningAsError=true",
         "-R", directory, "-o", directory/(name+".olean"), source)
    lean("leanchecker", name)
    replay(directory/"problem.cnf", directory/"refutation.lrat")
    print("Lean and independent LRAT replay verified the Core SWAR block for all input word pairs "
          "whose preceding byte is at most F4, including all reachable accepted prefixes.")


def source_cli(argv):
    import tempfile
    parser = argparse.ArgumentParser(prog="utf8_core.sh", description="Check all eight UTF-8 lanes of a Core word.")
    parser.add_argument("core", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    core = json.loads(args.core.read_bytes())
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        source_utf8(core, args.output)
    else:
        with tempfile.TemporaryDirectory(prefix="utf8-core-") as stage:
            source_utf8(core, Path(stage))


def evidence(mode, facts, image, core, *parts):
    payloads = [part.read_bytes() if isinstance(part, Path) else part for part in parts]
    return json.loads(path_checker("receipt", encoded(dict(facts, mode=mode)), image.data, core, *payloads))


def validator_modules(image, core):
    """Collect raw registers at cutpoints using the independent ARM64 evaluator."""
    data = observer(image, core, "rows")
    return json.loads(path_checker("modules", data, models=[RELEASE]))


def public_contracts(core):
    functions = [{k: fn[k] for k in ('name', 'ret', 'public', 'ensures')}
                 for fn in core['fns'] if fn['name']['name'] == 'valid_utf8'
                 and fn['name']['module'] in ('payload', 'simdutf8')]
    doc = dict(functions=functions, specs=[fn['name'] for fn in core['spec_fns']])
    return json.loads(path_checker('validators', encoded(doc)))


def replay_definition(directory, source, name, paths, *args):
    import os
    import subprocess
    from macho import PIN

    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    subprocess.run(["lean", *args, "-DwarningAsError=true", "-R", directory,
                    "-o", source.with_suffix(".olean"), source], cwd=PIN, env=env, check=True)
    subprocess.run(["leanchecker", name], env=env, cwd=PIN, check=True)


def bind_source(image, checked, canonical, ofuda, replay):
    identity = core_check("source", checked, canonical, ofuda, replay)
    transfer = core_check("compare", json.loads(checked), json.loads(canonical))
    linked = run_checker("image", ["linked"], [image.data, checked, image.data, canonical])
    return json.loads(run_checker("release/revision", ["binding"], [identity, linked, transfer]))


def write_json(path, data):
    import tempfile
    report = run_checker("checked_replay", ["pretty"], [encoded(data)])
    with tempfile.TemporaryDirectory(dir=path.parent) as scratch:
        output = Path(scratch) / "report"
        output.write_bytes(report)
        output.replace(path)


def verify_blocks(inputs, out):
    """Replay the signed packed predicate and its independent lane proof."""
    from core_binding import verify_frame
    from macho import PIN
    from core_binding import compile_module

    inputs, out = inputs.resolve(), out.resolve()
    image = Image(inputs / "image")
    core = (inputs / "core").read_bytes()
    ofuda = (inputs / "ofuda").read_bytes()
    signed = bind_source(image, core, (inputs / "artifact").read_bytes(), ofuda, (inputs / "source-replay.jsonl").read_bytes())
    spec = (inputs / "definitions").read_bytes()
    changed = path_checker("block", spec, ofuda).decode()
    part = out / "words"
    words = (RELEASE / "utf8_block_source_words.lean.inc").read_text()
    verify_frame(part, "Utf8BlockWords", "Norito.Release.Utf8BlockSource.packedLanes", words, namespace_audit=True)
    paths = [out, part, PIN / ".lake/build/lib/lean"]
    defs = out / "MakotoPkg/Defs.lean"
    defs.parent.mkdir(parents=True, exist_ok=True)
    defs.write_bytes(spec)
    replay_definition(out, defs, "MakotoPkg.Defs", paths, "-DautoImplicit=false", "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096")
    compile_module(out, "Utf8BlockSource", (RELEASE / "utf8_block_source.lean.inc").read_text(), paths)
    compile_module(out, "Utf8BlockControls", changed, paths)
    report = evidence("block", dict(signed=signed), image, core, spec, part / "Utf8BlockWords.lean",
                      part / "problem.cnf", part / "refutation.lrat", out / "Utf8BlockSource.lean", out / "Utf8BlockControls.lean")
    write_json(out / "utf8-block-source.json", report)
    return report


def result_sources():
    native = RELEASE.parent
    files = [native / "utf8_machine/selection.json"]
    for checker in (RELEASE / "utf8_paths", native / "utf8_machine", native / "image", native / "core_tables"):
        files.extend([checker / "Kamotsu.toml", *sorted((checker / "src").glob("*.mkt"))])
    return files


def public_result(inputs, stage):
    import subprocess
    from core_binding import module_identity_sources, objects, stale_archive_control
    from macho import PIN
    from core_binding import compile_module, utf8_controls

    files = [Path(__file__), RELEASE / "utf8_result.sh", RELEASE / "utf8_block_source.sh",
             RELEASE.parent / "core_axioms.lean.inc", RELEASE.parent / "core_binding.py",
             PIN / "audit/Norito/Utf8Machine.lean"]
    files.extend([RELEASE / "controls.sh", RELEASE / "literal_tools.sh", RELEASE.parent / "utf8.sh"])
    files.extend(RELEASE / "controls" / path for path in ("word_cases.json", "src/main.mkt", "Kamotsu.toml"))
    files.extend(RELEASE / ("utf8_" + name + ".lean.inc") for name in
                 ("block_source", "block_source_words", "result", "pack", "fullword", "scan_bytes", "scan",
                  "walk_source", "vector_result", "dispatch", "complete"))
    native_files = [*result_sources(), *module_identity_sources()]
    proof_source = {path: sha(path.read_bytes()) for path in [*files, *native_files]}
    original = {name: (inputs / name).read_bytes() for name in
                ("core", "artifact", "ofuda", "definitions", "image", "source-replay.jsonl")}
    snapshot = stage / "inputs"
    snapshot.mkdir()
    for name, data in original.items():
        (snapshot / name).write_bytes(data)
    image = Image(snapshot / "image")
    core = json.loads(original["core"])
    binding = bind_source(image, original["core"], original["artifact"], original["ofuda"], original["source-replay.jsonl"])
    entries = run(image, core, release=True)
    public = public_contracts(core)
    lib = PIN / ".lake/build/lib/lean"
    block = stage / "block"
    machine = block / "audit/Norito/Utf8Machine.lean"
    machine.parent.mkdir(parents=True)
    machine.write_bytes((PIN / "audit/Norito/Utf8Machine.lean").read_bytes())
    subprocess.run(["lake", "build", "--wfail", "Makoto.Utf8Pairs", "Makoto.Prelude", "Makoto.Proof.Termination"], cwd=PIN, check=True)
    replay_definition(block, machine, "audit.Norito.Utf8Machine", [block, lib], "-j1")
    block_report = verify_blocks(snapshot, block)
    full = stage / "full-word"
    paths = [stage, full, block, block / "words", lib]
    modules = {"MakotoPkg.Defs": sha(original["definitions"]), "audit.Norito.Utf8Machine": sha(machine.read_bytes())}
    for name, source in validator_modules(image, core):
        if name == "Utf8FullWord":
            full_report = compile_module(full, name, source, paths, sat=True)
            modules[name] = full_report["source"]
        else:
            modules[name] = compile_module(stage, name, source, paths)
    rejected = utf8_controls(snapshot / "image", snapshot / "core")
    compiled = objects(stage, paths)
    stale = stale_archive_control(stage, paths)
    require(all((inputs / name).read_bytes() == data == (snapshot / name).read_bytes() for name, data in original.items()),
            "proof inputs changed")
    require(all(sha(path.read_bytes()) == fingerprint for path, fingerprint in proof_source.items()),
            "proof source changed during verification")
    facts = dict(compiled_modules=compiled, stale_module_control=stale, signed=binding, block=block_report,
                 checked_entries=entries, modules=modules, native_mutations_rejected=rejected,
                 eight_byte_assembly=full_report, validator_axioms=(stage / "Utf8Complete-axioms.log").read_text().strip(),
                 public_entries=list(public), proof_directory=stage.name,
                 code_sha256={str(path.relative_to(RELEASE)) if path in native_files else path.name: checksum
                              for path, checksum in proof_source.items()})
    return evidence("public", facts, image, original["core"], original["definitions"], original["ofuda"])


def dependent_result(mode, public_file, stage):
    """Check either consumer against the exact archived proof selected by its receipt."""
    from core_binding import check_archive, objects, stale_archive_control
    from macho import PIN
    from core_binding import compile_module

    report = public_file.read_bytes()
    public = json.loads(report)
    leaf = run_checker("release/string_evidence", ["directory"], [report]).decode()
    archive = public_file.resolve().parent / leaf
    require(json.loads((archive / "utf8-result.json").read_bytes()) == public, "changed public UTF-8 receipt")
    paths = [stage, archive, archive / "full-word", archive / "block", archive / "block/words", PIN / ".lake/build/lib/lean"]
    inputs = archive / "inputs"
    image = Image(inputs / "image")
    raw = (inputs / "core").read_bytes()
    core = json.loads(raw)
    fids = {(f["name"]["module"], f["name"]["name"]): i for i, f in enumerate(core["fns"])}
    entries = image.core_entries(core)
    validator = fids["simdutf8", "valid_utf8"]
    imports, _ = linkage(image)
    if mode == "words":
        model = RELEASE / "utf8_words_result.lean.inc"
        files = [Path(__file__), RELEASE / "utf8_result.sh", model, *result_sources()]
        fingerprints = {path: sha(path.read_bytes()) for path in files}
        fid = fids["simdutf8", "utf8_words"]
        fn = core["fns"][fid]
        addr, body = entries[fid]
        terms = dict(specs=[f["name"] for f in core["spec_fns"]], requires=fn["requires"], ensures=fn["ensures"])
        edits, controls = json.loads(path_checker("words", encoded(terms), body))
        from macho import words as instructions

        selection = linked_entries(image, core, "utf8_machine")
        links = run_checker("image", ["linkage"], [image.data])
        covered = int(run_checker("utf8_machine", ["words"], [selection, links]))
        changed = json.loads(selection)
        for name, pc, word in controls:
            alternate = path_checker("edit", body, encoded([pc, None, word]))
            changed["entries"][PRIVATE]["code"] = instructions(alternate)
            try:
                run_checker("utf8_machine", ["words"], [encoded(changed), links])
            except ValueError:
                continue
            raise ValueError("accepted private UTF-8 mutation: " + name)
        compile_module(stage, "Utf8WordsResult", model.read_text(), paths)
        require(all(sha(path.read_bytes()) == expected for path, expected in fingerprints.items()),
                "private UTF-8 proof source changed during verification")
        facts = dict(public_proof_directory=str(archive), signed=public["signed"], entry_address=addr,
                     checked_instructions=covered, rejected_mutations=[label for label, _, _ in controls],
                     rejected_source_mutations=edits,
                     code_sha256={str(path.relative_to(RELEASE.parent)): h for path, h in fingerprints.items()})
        return evidence(mode, facts, image, raw, archive / "utf8-result.json", body, stage / "Utf8WordsResult.lean",
                        stage / "Utf8WordsResult.olean", Path(__file__))

    signed = bind_source(image, raw, (inputs / "artifact").read_bytes(), (inputs / "ofuda").read_bytes(),
                         (inputs / "source-replay.jsonl").read_bytes())
    plan = (RELEASE.parent / "text_object/core.json").read_bytes()
    selected = run_checker("core_tables", ["select"], [encoded(core), plan])
    int(run_checker("text_object", ["bind"], [selected]))
    fid = fids["text", "assign"]
    start, code = entries[fid]
    callee = entries[validator][0]
    packet = dict(base=start, code=Routine(start, code).words, validator=callee, copy=None,
                  imports=sorted(imports.items()))
    assignment = json.loads(run_checker("text_object", ["release"], [encoded(packet)]))
    words, observed = assignment["count"], assignment["observed"]
    post, changed = (run_checker("release/signed", [mode], [encoded(core)], trailing=[str(fid)]).decode()
                     for mode in ("assign", "assign-control"))
    doc = dict(observed, words=words, signed=post, altered=changed)
    source, control, edits = json.loads(path_checker("assign", encoded(doc), code,
        (RELEASE / "text_assign_result.lean.inc").read_bytes(), (RELEASE / "text_assign_control.lean.inc").read_bytes()))
    controls = []
    for offset, original, new in edits:
        changed = path_checker("edit", code, encoded([offset, original, new]))
        try:
            text_assignment(Routine(start, changed), callee, imports=imports)
        except ValueError as exc:
            controls.append(dict(pc=start+offset, original=original, replacement=new, reason=str(exc)))
        else:
            raise ValueError(f"accepted changed assignment at {offset:#x}")
    check_archive(public, archive, paths)
    compile_module(stage, "SpanHeap", (RELEASE / "span_heap.lean.inc").read_text(), paths)
    compile_module(stage, "TextAssignResult", source, paths)
    compile_module(stage, "TextAssignControl", control, paths)
    check_archive(public, archive, paths)
    facts = dict(signed=signed, start=start, validator=callee, reachable_words=words, observed=observed,
                 native_controls=controls, proof_directory=stage.name, compiled_modules=objects(stage, paths),
                 stale_module_control=stale_archive_control(stage, paths))
    return evidence(mode, facts, image, raw, report, code, post.encode(), stage / "TextAssignResult.lean",
                    stage / "TextAssignControl.lean", stage / "SpanHeap.lean")


def result_cli(argv):
    import tempfile

    parser = argparse.ArgumentParser(prog="utf8_result.sh", description="Replay signed UTF-8 and Text assignment proofs.")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--block", action="store_true", help="check the packed UTF-8 source predicate and mask edits")
    modes.add_argument("--assign", action="store_true", help="check the public Text assignment using utf8-result.json")
    modes.add_argument("--words", action="store_true", help="check the private scanner against a public proof directory")
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args(argv)
    args.out.mkdir(parents=True, exist_ok=True)
    if args.block:
        print(verify_blocks(args.inputs, args.out)["theorem"])
        return
    stage = Path(tempfile.mkdtemp(dir=args.out.resolve(), prefix="proofs-"))
    if args.assign:
        receipt = dependent_result("assign", args.inputs, stage)
        filename = "text-assign-result.json"
    elif args.words:
        receipt = dependent_result("words", args.inputs / "utf8-result.json", stage)
        filename = "utf8-words-result.json"
    else:
        receipt = public_result(args.inputs.resolve(), stage)
        filename = "utf8-result.json"
    write_json(stage / filename, receipt)
    write_json(args.out / filename, receipt | {"proof_directory": stage.name})
    if args.assign:
        print(receipt["theorem"], receipt["reachable_words"], len(receipt["native_controls"]))


if __name__=="__main__":
    if sys.argv[1:2] == ["--core"]:
        source_cli(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1:2] == ["--result"]:
        result_cli(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1:2] == ["--progress"]:
        progress_cli(sys.argv[2:])
        sys.exit(0)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact",type=Path)
    parser.add_argument("core",type=Path)
    parser.add_argument("--release", action="store_true")
    args=parser.parse_args()
    print(run(Image(args.artifact),json.loads(args.core.read_bytes()), release=args.release))
