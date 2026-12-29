"""Check all diagnostic write schedules following six specified Windows failures."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import subprocess

import core_link
import receipt
import refine
import write_schedules as writers


INPUTS = ("octet", "workspace", "pair")

# Each trigger fixes the reached reads and the allocation controls. The
# schedule and any unread input suffix are quantified by the final theorem.
CASES = {
    "octet_read": ("octet", "input := [.error 5]", refine.READ_ERROR, []),
    "workspace_alloc": ("workspace", "failAllocationAt := some 0", refine.ALLOC_ERROR, []),
    "pair_first_read": ("pair", "input := [.error 5]", refine.READ_ERROR, []),
    "pair_second_read": ("pair", "input := [.byte 0, .error 5]", refine.READ_ERROR, []),
    "pair_first_alloc": ("pair", "input := [.byte 0, .byte 0], failAllocationAt := some 0",
                         refine.ALLOC_ERROR, []),
    "pair_second_alloc": ("pair", "input := [.byte 0, .byte 0], failAllocationAt := some 1",
                          refine.ALLOC_ERROR, [4]),
}


PATCH = ("StackPatch", "PatchRoot", "PatchInstruction", "PatchCall", "PatchSeek",
         "PatchFrame", "PatchGraph", "Terminal")


FAILURES = ("pair_second_read", "pair_first_alloc", "pair_second_alloc")
PATHS = ("Eof", "Byte", "Handle", "Pipe")


def scope(case):
    # Keep the first-read program at top level for the normal proof.
    # Give the other three tables disjoint names so Lean can import
    # every case and check that their PE definitions are identical.
    return "".join(word.capitalize() for word in case.split("_")) if case in FAILURES else ""


SCOPES = {scope(case) for case in FAILURES}


def prelude(module):
    return refine.PRELUDE + (f"namespace {module}\n" if module in SCOPES else "")


def qualified(module, title):
    return f"{module}.{title}" if module in SCOPES else title


def parsed_source(module, arch, binary):
    # Hints used in symbolic execution have to equal the image derived
    # by the Lean loader from the literal PE in the table's data module.
    return (f"import Lean\nimport {module}Data\n" + prelude(module)
            + refine.parsed_image(arch, receipt.parse_image(binary, arch)))


def pair_source(task, **fields):
    payload = json.dumps(dict(task=task, **fields), separators=(",", ":")).encode()
    return refine.run_checker("windows/pair_sources", [], [payload]).decode()


def terminal_source(arch, frames, links):
    return pair_source("terminal", arch=arch, frames=len(frames), links=links)


def render_pair(task, case, **fields):
    module = scope(case)
    return json.loads(pair_source(task, case=case, module=module, prelude=prelude(module), **fields))


def pair_modules(arch, binary, case, frames, links):
    """Use the same generated modules for Lean replay and archive comparison."""
    module = scope(case)
    parsed = parsed_source(module, arch, binary)
    terminals, parts, stable = render_pair(
        "stable", case, arch=arch, frames=len(frames), links=links, part=writers.PART, batch=writers.BATCH)
    leaves, arrivals = render_pair("arrivals", case, arch=arch)
    return parsed, terminals, parts, stable, leaves, arrivals


def compile_parts(directory, pool, parts):
    def check(name):
        if refine.compile_module(directory, name, parts[name]):
            raise ValueError(f"unexpected proof output for {name}")

    list(pool.map(check, parts))


def conclude(directory, case, module, size):
    title, code = render_pair("conclude", case, size=size)
    if refine.compile_module(directory, module + "All", code) != [refine.axioms(qualified(module, title))]:
        raise ValueError(f"unexpected pair control dependencies for {case}")
    return title


def prove_normal(directory):
    for module in ("PairBytes", "PairNormalEof", "PairNormalHandle", "PairNormalPipe", "PairNonfatal"):
        expected = [refine.axioms("pair_normal")] if module == "PairNonfatal" else []
        if refine.compile_module(directory, module, writers.source(module)) != expected:
            raise ValueError(f"unexpected pair execution proof output for {module}")
    return "pair_normal"


def prove_pair(directory, pool, arch, binary, graphs):
    controls = {"pair": prove_normal(directory)}
    for module in (*PATCH, "PairFailures", "StackUpdates", "HandleCalls"):
        if refine.compile_module(directory, module, writers.source(module)):
            raise ValueError(f"unexpected proof output from {module}")
    for case in FAILURES:
        frames, links = graphs[case]
        module = scope(case)
        parsed, terminals, parts, stable, leaves, arrivals = pair_modules(arch, binary, case, frames, links)
        if refine.compile_module(directory, module + "Parsed", parsed):
            raise ValueError(f"unexpected parsed image output for {case}")
        if refine.compile_module(directory, module + "Terminals", terminals):
            raise ValueError(f"unexpected exit proof output for {module}")
        compile_parts(directory, pool, parts)
        expected = [refine.axioms(qualified(module, "stable_graph"))]
        if refine.compile_module(directory, module + "Stable", stable) != expected:
            raise ValueError(f"unexpected stack independence proof dependencies for {module}")
        compile_parts(directory, pool, leaves)
        if refine.compile_module(directory, module + "Arrivals", arrivals):
            raise ValueError(f"unexpected prefix coverage output for {module}")
        controls[case] = conclude(directory, case, module, len(links))
        print(f"{arch} {case} replayed for all preceding read values", flush=True)
    return controls


def coverage_source(controls):
    return pair_source("coverage", controls=controls, prelude=refine.PRELUDE)


def verify_cases(directory, controls):
    if refine.compile_module(directory, "PairCoverage", writers.source("PairCoverage")):
        raise ValueError("unexpected proof output from PairCoverage")
    code = coverage_source(controls)
    if refine.compile_module(directory, "PairAll", code) != [refine.axioms("pair_all")]:
        raise ValueError("unexpected combined pair proof dependencies")
    controls["pair_all"] = "pair_all"


def pair_control_sources(arch, binary, graphs, first_read):
    sources = {}
    controls = {"pair": "pair_normal", "pair_first_read": first_read}
    for case in FAILURES:
        frames, links = graphs[case]
        module = scope(case)
        parsed, terminals, parts, stable, leaves, arrivals = pair_modules(arch, binary, case, frames, links)
        sources[module + "Parsed"] = parsed
        sources[module + "Terminals"] = terminals
        sources.update(parts)
        sources[module + "Stable"] = stable
        sources.update(leaves)
        sources[module + "Arrivals"] = arrivals
        controls[case], sources[module + "All"] = render_pair("conclude", case, size=len(links))
    sources["PairAll"] = coverage_source(controls)
    return sources


def generator_source(inputs, arch):
    images = [[name, inputs[name].hex()] for name in INPUTS]
    cases = [[case, name, fields, list(message), live] for case, (name, fields, message, live) in CASES.items()]
    return writers.render("errors", arch=arch, images=images, cases=cases)


def compile_generator(directory, inputs, arch):
    main = generator_source(inputs, arch)
    modules = (*writers.MODEL, "WriteIndexed", "DiagnosticGraph", "DiagnosticPrefix", "DiagnosticGenerator")
    return writers.compile_tool(directory, modules, "DiagnosticMain", main)


def diagnostic_data(module, arch, binary, fields, message, live, frames):
    return writers.render("data", diagnostic=True, scope=prelude(module), arch=arch,
                          binary=binary.hex(), fields=fields, message=list(message), live=live, frames=frames)


def diagnostic_part(module, size, start, links):
    return tuple(writers.render("part", diagnostic=True, scope=prelude(module), module=module,
                                size=size, start=start, links=links))


def diagnostic_join(module, modules, names, size, title):
    return writers.render("join", diagnostic=True, scope=prelude(module), modules=modules,
                          names=names, size=size, title=title)


def error_sources(module, arch, binary, case, size):
    parsed = parsed_source(module, arch, binary)
    title = case + "_fatal"
    code = f"import {module}Parsed\nimport {module}Result\nimport RegisterUpdates\nimport ReadControl\n" + refine.PRELUDE + f"""
set_option cbv.maxSteps 50000000

private theorem reached (e : Nat) (h38 : e % 2^32 ≠ 38) (h109 : e % 2^32 ≠ 109) :
    quietRun {{parsed with scenario := {{input := [Input.error (e % 2^32)]}}}}
      (initial parsed) 4096 = some (.inr frame0.state) := by
  cbv

theorem {title} (cfg : Scenario) (e : Fin (2^32)) (h38 : e.val ≠ 38) (h109 : e.val ≠ 109)
    (tail : List Input) :
    Checks program {{cfg with input := Input.error e.val :: tail}}
      ⟨[], 1, writeOutput cfg [] 0 [readFailure.err], []⟩ :=
  fatal_of_quiet (get := lookupFrame) [] parsed_eq reached rfl rfl
    (by decide : 0 < {size}) closed cfg e h38 h109 tail

#print axioms {title}
"""
    return title, parsed, code


def prove_errors(directory, arch, binary, case, size):
    module = "".join(word.capitalize() for word in case.split("_"))
    title, parsed, code = error_sources(module, arch, binary, case, size)
    if refine.compile_module(directory, module + "Parsed", parsed):
        raise ValueError(f"unexpected parsed image output for {case}")
    if refine.compile_module(directory, module + "Fatal", code) != [refine.axioms(title)]:
        raise ValueError(f"unexpected read error proof dependencies for {case}")
    return title


def workspace_source(size):
    return "import WorkspaceAllocResult\nimport ControlRun\n" + refine.PRELUDE + f"""
theorem workspace_all (cfg : Scenario) : Checks program cfg (workspaceResult message cfg) :=
  workspace_of_graph root (by decide +kernel) (by decide +kernel) (by decide : 0 < {size}) closed cfg

#print axioms workspace_all
"""


def octet_source():
    return "import OctetReadFatal\nimport OctetNonfatal\n" + refine.PRELUDE + """
theorem octet_all (cfg : Scenario) (first : ReadEvent) (tail : List Input) :
    Checks program {cfg with input := first.input :: tail} (octetObservation cfg first) :=
  octet_controls octet_nonfatal octet_read_fatal cfg first tail

#print axioms octet_all
"""


def prove_controls(directory, arch, inputs, entries):
    if refine.compile_module(directory, "ControlRun", writers.source("ControlRun")):
        raise ValueError("unexpected proof output from ControlRun")
    code = workspace_source(entries["workspace_alloc"]["frames"])
    if refine.compile_module(directory, "WorkspaceAll", code) != [refine.axioms("workspace_all")]:
        raise ValueError("unexpected workspace allocation proof dependencies")
    controls = {"workspace": "workspace_all"}
    for module in (*refine.READ_MODEL, "RegisterUpdates", "ReadControl"):
        if refine.compile_module(directory, module, writers.source(module)):
            raise ValueError(f"unexpected proof output from {module}")
    for case in ("octet_read", "pair_first_read"):
        binary = inputs[CASES[case][0]]
        controls[case] = prove_errors(directory, arch, binary, case, entries[case]["frames"])
    if refine.compile_module(directory, "OctetNonfatal", writers.source("OctetNonfatal")) != [
            refine.axioms("octet_nonfatal")]:
        raise ValueError("unexpected octet nonfatal proof dependencies")
    if refine.compile_module(directory, "OctetAll", octet_source()) != [refine.axioms("octet_all")]:
        raise ValueError("unexpected octet control proof dependencies")
    controls["octet"] = "octet_all"
    return controls


def control_sources(arch, inputs, graphs):
    """Render the generator and controls from the six recovered diagnostic tables."""
    if graphs.keys() != CASES.keys() or any(not frames or len(frames) != len(links)
                                           for frames, links in graphs.values()):
        raise ValueError("incomplete diagnostic tables")
    sources = {"DiagnosticMain": generator_source(inputs, arch),
               "WorkspaceAll": workspace_source(len(graphs["workspace_alloc"][0])),
               "OctetAll": octet_source()}
    titles = {}
    for case in ("octet_read", "pair_first_read"):
        module = "".join(word.capitalize() for word in case.split("_"))
        binary = inputs[CASES[case][0]]
        title, parsed, code = error_sources(module, arch, binary, case, len(graphs[case][0]))
        titles[case] = title
        sources[module + "Parsed"] = parsed
        sources[module + "Fatal"] = code
    sources.update(pair_control_sources(arch, inputs["pair"], graphs, titles["pair_first_read"]))
    return sources


def prove_core(directory, programs):
    for module, code in (("CoreSource", writers.source("CoreSource")), ("CorePrograms", programs)):
        if refine.compile_module(directory, module, code):
            raise ValueError(f"unexpected Core proof output for {module}")
    for name, title in core_link.theorems(False).items():
        module = name.capitalize() + "Source"
        if refine.compile_module(directory, module, writers.source(module)) != [refine.axioms(title)]:
            raise ValueError(f"unexpected Core proof dependencies for {name}")
    return core_link.theorems(False)


def run(args, directory):
    raw = args.report.read_bytes()
    report = json.loads(raw)
    if report["architecture"] != args.arch:
        raise ValueError("wrong architecture for diagnostic replay")
    refine.check_model(report)
    inputs = {}
    for name in INPUTS:
        binary = (args.inputs / f"{name}.exe").read_bytes()
        if receipt.digest("artifact", binary) != report["entries"][name]["artifact"]:
            raise ValueError(f"changed executable for {name}")
        receipt.parse_image(binary, args.arch)
        inputs[name] = binary

    programs = core_link.programs(args.report.parent, report["entries"])
    refine.prepare_toolchain(directory)
    tool = compile_generator(directory, inputs, args.arch)
    for module in ("WriteInstructions", "WriteCalls", "WriteSeek", "WritePlan", "DiagnosticProof"):
        if refine.compile_module(directory, module, writers.source(module)):
            raise ValueError(f"unexpected proof output from {module}")

    entries, graphs = {}, {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for case, (name, fields, message, live) in CASES.items():
            lines = subprocess.check_output([tool, case], cwd=directory, encoding="utf-8").splitlines()
            frames, links = writers.parse_graph(lines)
            if case in FAILURES:
                graphs[case] = frames, links
            edges = sum(map(len, links))
            print(f"{args.arch} {case}: {len(frames)} frames, {edges} responses", flush=True)
            module = "".join(word.capitalize() for word in case.split("_"))
            code = diagnostic_data(module, args.arch, inputs[name], fields, message, live, frames)
            if refine.compile_module(directory, module + "Data", code):
                raise ValueError(f"unexpected table output for {case}")
            modules, names = writers.replay_parts(directory, pool, module, links, diagnostic_part)
            title = case + "_diagnostic"
            proof = diagnostic_join(module, modules, names, len(frames), title)
            expected = refine.axioms(qualified(module, title))
            if refine.compile_module(directory, module + "Result", proof) != [expected]:
                raise ValueError(f"unexpected diagnostic proof dependencies for {case}")
            print(f"{args.arch} {case} replayed in kernel", flush=True)
            entries[case] = dict(artifact=report["entries"][name]["artifact"], trigger=fields,
                                 message_hex=message.hex(), live=live, frames=len(frames),
                                 responses=edges, theorem=title)
    controls = prove_controls(directory, args.arch, inputs, entries)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        controls.update(prove_pair(directory, pool, args.arch, inputs["pair"], graphs))
    verify_cases(directory, controls)
    core_theorems = prove_core(directory, programs)
    releases = writers.prove_releases(directory, args.report.parent, report["entries"], writers=False)
    return dict(architecture=args.arch, entries=entries, controls=controls,
                core_theorems=core_theorems, release_theorems=releases,
                contract_theorems=core_link.contract_theorems(False),
                report_sha256=hashlib.sha256(raw).hexdigest(),
                source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sorted(directory.glob("*.lean"))})


if __name__ == "__main__":
    writers.run_driver(__doc__, run)
