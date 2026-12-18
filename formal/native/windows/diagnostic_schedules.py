"""Check all diagnostic write schedules following six specified Windows failures."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import subprocess

import core_link
import pair_controls
import pe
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


def generator_source(inputs, arch):
    main = "import DiagnosticGenerator\n" + refine.PRELUDE
    for name in INPUTS:
        main += refine.program(arch, inputs[name], f"pe_{name}")
    main += """
def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected a diagnostic case")
  match name with
"""
    for case, (name, fields, message, live) in CASES.items():
        main += f'  | "{case}" => generateDiagnostic pe_{name} {{ {fields} }} {list(message)} {live}\n'
    return main + '  | _ => throw (IO.userError "unknown diagnostic case")\n'


def compile_generator(directory, inputs, arch):
    main = generator_source(inputs, arch)
    modules = (*writers.MODEL, "WriteIndexed", "DiagnosticGraph", "DiagnosticPrefix", "DiagnosticGenerator")
    return writers.compile_tool(directory, modules, "DiagnosticMain", main)


def diagnostic_data(module, arch, binary, fields, message, live, frames):
    code = "import PE\nimport DiagnosticGraph\n" + pair_controls.prelude(module)
    code += refine.program(arch, binary)
    code += f"def trigger : Scenario := {{ {fields} }}\n"
    code += f"def message : List Nat := {list(message)}\ndef live : List Nat := {live}\n"
    return code + writers.lookup_source(frames)


def diagnostic_part(module, size, start, links):
    code = f"import {module}Data\n" + pair_controls.prelude(module)
    names = []
    for offset in range(0, len(links), writers.BATCH):
        first = start + offset
        batch = links[offset:offset+writers.BATCH]
        names.append(f"range{first}")
        code += f"""
theorem range{first} : Covered (program.map normalized) live lookupFrame {size} {first} {len(batch)} :=
  diagnosticRange (file := program.map normalized) (live := live) (get := lookupFrame)
    (size := {size}) (start := {first}) (rows := {batch}) (by decide +kernel)
"""
    return code, names


def diagnostic_join(module, modules, names, size, title):
    imports = "".join(f"import {name}\n" for name in modules)
    return imports + "import DiagnosticProof\n" + pair_controls.prelude(module) + f"""
theorem root : diagnosticRoot program trigger message (lookupFrame 0) = true := by decide +kernel

theorem closed : Covered program live lookupFrame {size} 0 {size} := by
  have proof := {writers.join_ranges(names, "joinDiagnostics")}
  rw [normalizeFile] at proof
  exact proof

theorem {title} (schedule : Scenario) (suffix : List Input) :
    let cfg := withWrites trigger schedule
    Checks program {{cfg with input := cfg.input ++ suffix}}
      ⟨[], 1, writeOutput cfg [] 0 [message], live⟩ :=
  (diagnostic_of_graph root (by decide : 0 < {size}) closed schedule).append suffix

#print axioms {title}
"""


def error_sources(module, arch, binary, case, size):
    parsed = pair_controls.parsed_source(module, arch, binary)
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
    sources.update(pair_controls.control_sources(arch, inputs["pair"], graphs, titles["pair_first_read"]))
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
        pe.parse(binary, args.arch)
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
            if case in pair_controls.FAILURES:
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
            expected = refine.axioms(pair_controls.qualified(module, title))
            if refine.compile_module(directory, module + "Result", proof) != [expected]:
                raise ValueError(f"unexpected diagnostic proof dependencies for {case}")
            print(f"{args.arch} {case} replayed in kernel", flush=True)
            entries[case] = dict(artifact=report["entries"][name]["artifact"], trigger=fields,
                                 message_hex=message.hex(), live=live, frames=len(frames),
                                 responses=edges, theorem=title)
    controls = prove_controls(directory, args.arch, inputs, entries)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        controls.update(pair_controls.prove(directory, pool, args.arch, inputs["pair"], graphs))
    pair_controls.verify_cases(directory, controls)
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
