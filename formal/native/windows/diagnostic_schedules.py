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


def compile_generator(directory, inputs, arch):
    main = "import DiagnosticGenerator\n" + refine.PRELUDE
    for name, binary in inputs.items():
        main += refine.program(arch, binary, f"pe_{name}")
    main += """
def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "expected a diagnostic case")
  match name with
"""
    for case, (name, fields, message, live) in CASES.items():
        main += f'  | "{case}" => generateDiagnostic pe_{name} {{ {fields} }} {list(message)} {live}\n'
    main += '  | _ => throw (IO.userError "unknown diagnostic case")\n'
    modules = (*writers.MODEL, "WriteIndexed", "DiagnosticGraph", "DiagnosticPrefix", "DiagnosticGenerator")
    return writers.compile_tool(directory, modules, "DiagnosticMain", main)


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


def prove_errors(directory, arch, binary, case, size):
    module = "".join(word.capitalize() for word in case.split("_"))
    parsed = pair_controls.parsed_source(module, arch, binary)
    if refine.compile_module(directory, module + "Parsed", parsed):
        raise ValueError(f"unexpected parsed image output for {case}")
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
    if refine.compile_module(directory, module + "Fatal", code) != [refine.axioms(title)]:
        raise ValueError(f"unexpected read error proof dependencies for {case}")
    return title


def prove_controls(directory, arch, inputs, entries):
    if refine.compile_module(directory, "ControlRun", writers.source("ControlRun")):
        raise ValueError("unexpected proof output from ControlRun")
    size = entries["workspace_alloc"]["frames"]
    code = "import WorkspaceAllocResult\nimport ControlRun\n" + refine.PRELUDE + f"""
theorem workspace_all (cfg : Scenario) : Checks program cfg (workspaceResult message cfg) :=
  workspace_of_graph root (by decide +kernel) (by decide +kernel) (by decide : 0 < {size}) closed cfg

#print axioms workspace_all
"""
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
    code = "import OctetReadFatal\nimport OctetNonfatal\n" + refine.PRELUDE + """
theorem octet_all (cfg : Scenario) (first : ReadEvent) (tail : List Input) :
    Checks program {cfg with input := first.input :: tail} (octetObservation cfg first) :=
  octet_controls octet_nonfatal octet_read_fatal cfg first tail

#print axioms octet_all
"""
    if refine.compile_module(directory, "OctetAll", code) != [refine.axioms("octet_all")]:
        raise ValueError("unexpected octet control proof dependencies")
    controls["octet"] = "octet_all"
    return controls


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
    for name in ("octet", "workspace", "pair"):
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
            code = "import PE\nimport DiagnosticGraph\n" + pair_controls.prelude(module)
            code += refine.program(args.arch, inputs[name])
            code += f"def trigger : Scenario := {{ {fields} }}\n"
            code += f"def message : List Nat := {list(message)}\ndef live : List Nat := {live}\n"
            code += writers.lookup_source(frames)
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
    return dict(architecture=args.arch, entries=entries, controls=controls,
                core_theorems=core_theorems,
                report_sha256=hashlib.sha256(raw).hexdigest(),
                source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sorted(directory.glob("*.lean"))})


if __name__ == "__main__":
    writers.run_driver(__doc__, run)
