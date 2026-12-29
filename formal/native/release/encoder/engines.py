"""Bridge the existing Mach-O, symbolic execution and Lean engines to Makoto."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from crc64_edges import check_machine as crc64
from macho import Image
from norito import write_json
from prepared_frame import prepared_obligation as obligation, prepared_preflight as preflight
from prepared_frame import ReleaseFrame, run as frame
from release.checksum_domains import crc_progress


def unique(pairs):
    # The symbolic executor and the byte-oriented reader must agree on fields.
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("duplicate key in emitted Core")
    return record


def observation(trace, name, state):
    if name in trace:
        raise ValueError("duplicate frame observation")
    trace[name] = {key: getattr(state, key) for key in
                   ("nonempty", "padded", "caller_instructions", "crc_calls", "zero_calls")}


def invoke(task, image, output, *args):
    if task == "obligation":
        core, goal = args
        source = json.loads(core.read_bytes(), object_pairs_hook=unique)
        proof, result = obligation(Image(image), source, release=True)
        goal.write_bytes(proof.encode())
    elif task == "preflight":
        core, folder = args
        result = preflight(image, core, folder, release=True)
    elif task == "crc64":
        result = crc64(image, "_mk_crc64_update", True)
    elif task == "progress":
        folder, = args
        result = crc_progress(image, None, folder)
    elif task == "frame":
        folder, observations, *archive = args
        trace = {}
        result = frame(image, folder, *archive, path_type=ReleaseFrame,
                       on_verified=lambda name, state: observation(trace, name, state))
        write_json(observations, trace)
    else:
        raise ValueError("unknown machine proof")
    write_json(output, result)


def start_projection(image, core, fid, pc, code):
    from core_arm import run as machine
    from core_expr import Terms
    from core_memory import StructReturn
    from core_source import inputs
    from release.header_writer import projection

    class CompleteSlot(StructReturn):
        def slot(self, terms, registers):
            return self.join(terms, list(reversed(registers[-2])))

    terms = Terms()
    function = core["fns"][fid]
    _, registers, domain = inputs(core, function, terms)
    result = CompleteSlot(core, function["ret"])
    result.start(terms, registers)
    visited = set()
    paths, refused = machine(code, registers, terms, domain, 320, False, pc, image, result,
                             record_return=lambda _, counts: visited.update(counts))
    if not paths or refused:
        raise ValueError("partial encoder initializer")
    return projection("encoder", terms, [terms.outcomes(paths, 320)], layout=result.fields,
                      size=result.size, visited=sorted(visited), words=len(code)//4)


def observe(mode, work):
    """Run independent machine and signed-contract observations on the supplied copies."""
    from copy import copy
    from norito import signed_clauses
    from release.header_writer import primitive_modules, writer_refusal

    core = json.loads((work / "inputs/core").read_bytes())
    image = Image(work / "inputs/image")
    fid, linked, changed = json.loads((work / "ids").read_bytes())
    result = dict(signed=signed_clauses(core, mode, fid), changed=signed_clauses(changed, mode, fid))
    entries = image.core_entries(core)
    pc, code = entries[fid]
    child, callee = entries[linked]
    if code != (work / "code").read_bytes() or callee != (work / "child").read_bytes():
        raise ValueError("inconsistent projection ranges")
    if mode == "start":
        cases = json.loads((work / "cases").read_bytes())
        result.update(projection=start_projection(image, core, fid, pc, code),
                      models=[start_projection(image, core, fid, pc, bytes(data)) for _, data in cases])
    elif mode == "seal":
        primitive, _ = primitive_modules(image, core)
        (work / "FramePrimitiveProjection").write_text(primitive["FramePrimitiveProjection"])
        module, projected, _, _ = writer_refusal(image, core, "seal_frame")
        (work / module).write_text(projected)
        pos = image.text.offset + child - image.text.addr
        altered = copy(image)
        altered.data = image.data[:pos] + (work / "altered").read_bytes() + image.data[pos + len(callee):]
        _, other, _, _ = writer_refusal(altered, core, "seal_frame")
        if projected == other:
            raise ValueError("failed to read the altered X1 from the callee refusal")
        result.update(pc=pc, child=child, refusal=other)
    else:
        raise ValueError("unknown projection")
    write_json(work / "projection", result)


def proof(work, stage, modules):
    """Replay the shared Lean, archive and SAT engines in the requested dependency order."""
    from core_binding import check_archive, objects, replay, stale_archive_control
    from release.acyclic_progress import compile_module
    from release.header_writer import sat_module

    def paths(name):
        return [Path(s).resolve() for s in (work / name).read_text().splitlines()]

    search = paths("paths")
    for entry in (work / "imports").read_text().splitlines():
        receipt = json.loads((work / entry).read_bytes())
        directory = (work / (entry + "-folder")).resolve()
        custom = work / (entry + "-paths")
        check_archive(receipt, directory, paths(custom) if custom.exists() else search)
    for directory in paths("replay"):
        replay(directory / "problem.cnf", directory / "refutation.lrat")
    result = dict(modules={})
    sources = json.loads((work / "sources").read_bytes())
    for module in modules:
        name = Path(module).name
        text = sources[name] if name in sources else (work / name).read_text()
        if "/" in module:
            result["sat"] = sat_module((stage / module).parent, name, text, search)
        else:
            result["modules"][name] = compile_module(stage, name, text, search)
    result.update(compiled_modules=objects(stage, search), stale_module_control=stale_archive_control(stage, search))
    write_json(work / "observations", result)


def words(mode, image_file, core_file, archive, receipt, out):
    """Project ARM words independently and execute the native checker's Lean jobs."""
    from core_binding import encoded, run_checker
    from release.acyclic_progress import compile_module
    from release.header_writer import word_projection

    def tool(action, *inputs):
        return run_checker("release/kernel_words", [action, mode], inputs)

    image, raw = Image(image_file), core_file.read_bytes()
    binding = json.loads(tool("bind", image.data, raw, receipt.read_bytes()))
    core = json.loads(raw)
    header = mode == "header"
    name = "HeaderWordStore" if header else "FrameWordRange"
    root = Path(__file__).resolve().parents[1]
    source = archive.read_bytes()
    projection = word_projection(image, core, not header).encode()
    template = root / ("header_word_store_kernel.lean.inc" if header else "frame_word_range_kernel.lean.inc")
    replacement = tool("project", source, projection, template.read_bytes())
    out.mkdir(parents=True, exist_ok=True)
    modules = {}

    def template_for(role):
        return (root / "kernel_words" / (name + role + ".lean.inc")).read_bytes()

    def compile_source(label, body, folder=out, extra=()):
        modules[label] = compile_module(folder, label, body.decode(), [folder, *extra])

    compile_source(name, replacement)
    tool("axioms", (out / (name + "-axioms.log")).read_bytes())
    contract = template_for("Interface")
    if header:
        compile_source("ArchivedHeaderWordStore", tool("interface", source, contract))
        compile_source(name + "Interface", contract)
    else:
        folder = out / "interface"
        folder.mkdir(exist_ok=True)
        compile_source(name + "Interface", tool("interface", replacement, contract), folder, [archive.parent.resolve()])

    fid, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "frame", "name": "write_word"})
    pc, code = image.core_entries(core)[fid]
    metadata = encoded([pc, image.text.offset, image.text.addr])
    record, data = tool("mutate", image.data, code, metadata).split(b"\n", 1)
    mutant = out / "changed-store.macho"
    mutant.write_bytes(data)
    altered = word_projection(Image(mutant), core, not header)
    compile_source("Changed" + name, tool("control", altered.encode(), template_for("Control")))
    compile_source(name + "Boundaries", template_for("Boundaries"))
    obs = dict(modules=modules, mutation=json.loads(record), binding=binding)
    result = tool("report", encoded(obs), source, code, (out / (name + ".olean")).read_bytes())
    write_json(out / ("fixed-header-word.json" if header else "frame-word-range.json"), json.loads(result))


def rebuild_words(image, proof, out):
    """Observe live imports, then check the original and rebuilt objects independently."""
    import os
    import shutil
    import subprocess
    import tempfile
    from core_binding import assert_objects, closure, encoded, run_checker
    from macho import PIN
    from release.acyclic_progress import compile_module
    from release.header_writer import sat_module
    from release.string_results import archived

    receipt, archive = archived(proof)
    pins = json.loads(run_checker("saniwa/concrete_receipts", ["pins"], []))
    raw = image.read_bytes()
    common = dict(receipt=receipt, pins=pins)

    def project(task, *inputs):
        return run_checker("release/kernel_words", task, inputs)

    project(["identity"], encoded(common), raw)
    support = PIN / ".lake/build/lib/lean"
    roots = [archive, archive / "imports", support]

    def objects(search):
        return closure([search[0] / "PreparedCrcMachine.olean"], search, artifact_roots=search)

    common["objects"] = objects(roots)
    assert_objects(receipt["compiled_modules"], common["objects"])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    graph, sources, paths = {}, {}, {}
    for name in common["objects"]:
        rel = Path(*name.split("."))
        folder = next(r for r in roots if (r / rel.with_suffix(".olean")).is_file())
        paths[(folder / rel.with_suffix(".olean")).resolve()] = name
        sources[name] = (PIN if folder == support else folder) / rel.with_suffix(".lean")
    for name, source in sources.items():
        imports = subprocess.check_output(["lean", "--deps", source], cwd=PIN, env=env, text=True)
        graph[name] = sorted({paths[p] for line in imports.splitlines() if (p := Path(line).resolve()) in paths})
    common["graph"] = graph
    plan = json.loads(project(["plan"], encoded(common), raw))

    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix="proofs-", dir=out))
    refutations = {}
    search = [stage, *roots]
    for name, task in plan["jobs"]:
        body = sources[name].read_bytes()
        if task == "refute":
            certs = stage / "refutations" / name
            refutations[name] = sat_module(certs, name, body.decode(), search)
            for ext in (".lean", ".olean"):
                shutil.copyfile(certs / (name + ext), stage / (name + ext))
        else:
            template = b"" if task == "import" else (Path(__file__).resolve().parents[1] / (task + ".lean.inc")).read_bytes()
            source = project(["rewrite", name], body, template)
            compile_module(stage, name, source.decode(), search)

    common.update(after=objects(search), directory=stage.name, refutations=refutations)
    for label, imports in (("Before", roots), ("After", search)):
        audit = stage / label
        audit.mkdir()
        compile_module(audit, "Inspect", plan["inspect"], [audit, *imports])
        common[label.lower() + "_log"] = (audit / "Inspect-axioms.log").read_text()
    result = json.loads(project(["complete"], encoded(common), raw))
    write_json(stage / "kernel-words.json", result)
    write_json(out / "kernel-words.json", result)
    print(len(result["removed_axioms"]), "reflected assertions eliminated from", result["theorem"])


if __name__ == "__main__":
    if sys.argv[1] == "rebuild-words":
        rebuild_words(*(Path(p).resolve() for p in sys.argv[2:]))
    elif sys.argv[1] == "check-word":
        words(sys.argv[2], *(Path(p).resolve() for p in sys.argv[3:]))
    elif sys.argv[1] == "observe":
        observe(sys.argv[2], Path(sys.argv[3]))
    elif sys.argv[1] == "proof":
        proof(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4:])
    else:
        invoke(sys.argv[1], *map(Path, sys.argv[2:]))
