"""Check that saved pair inputs cannot change a diagnostic response."""

import pe
import refine
import symbolic
import terminal
import write_schedules as writers


CUT = {"x86_64": 3912, "aarch64": 4032}
PATCH = ("StackPatch", "PatchRoot", "PatchInstruction", "PatchCall", "PatchSeek",
         "PatchFrame", "PatchGraph", "Terminal")


FAILURES = {"pair_second_read": (0, "none"), "pair_first_alloc": (1, "some 0"),
            "pair_second_alloc": (2, "some 1")}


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
            + symbolic.parsed(arch, pe.parse(binary, arch)))


def stable_part(module, cut, start, links):
    code = f"import {module}Terminals\nimport PatchGraph\n" + prelude(module)
    names = []
    offset = 0
    while offset < len(links):
        first = start + offset
        name = f"stable{first}"
        names.append(name)
        if not links[offset]:
            code += f"""
theorem {name} : StableRange parsed live {cut} lookupFrame {first} 1 :=
  stableExit (get := lookupFrame) (i := {first}) terminal{first}
"""
            offset += 1
            continue
        size = 1
        while size < writers.BATCH and offset + size < len(links) and links[offset + size]:
            size += 1
        code += f"""
theorem {name} : StableRange parsed live {cut} lookupFrame {first} {size} := by
  have h := stableRetry (p := normalized parsed) (live := live) (cut := {cut})
    (get := lookupFrame) (start := {first}) (len := {size}) (by decide +kernel)
  rw [normalized_eq] at h
  exact h
"""
        offset += size
    return code, names


def stable_sources(module, arch, frames, links):
    cut = CUT[arch]
    terminals = f"import {module}Parsed\nimport ReadExecution\nimport Terminal\n" + prelude(module)
    terminals += terminal.terminal_source(arch, frames, links)
    parts, names = {}, []
    for start in range(0, len(links), writers.PART):
        part, ranges = stable_part(module, cut, start, links[start:start + writers.PART])
        parts[f"{module}StablePart{start}"] = part
        names.extend(ranges)
    imports = "".join(f"import {name}\n" for name in parts)
    code = imports + prelude(module) + f"""
theorem stable_graph : StableRange parsed live {cut} lookupFrame 0 {len(links)} :=
  {writers.join_ranges(names, "joinStable")}

#print axioms stable_graph
"""
    return terminals, parts, code


def compile_parts(directory, pool, parts):
    def check(name):
        if refine.compile_module(directory, name, parts[name]):
            raise ValueError(f"unexpected proof output for {name}")

    list(pool.map(check, parts))


def prove_stable(directory, pool, module, arch, frames, links):
    terminals, parts, code = stable_sources(module, arch, frames, links)
    if refine.compile_module(directory, module + "Terminals", terminals):
        raise ValueError(f"unexpected exit proof output for {module}")
    compile_parts(directory, pool, parts)
    if refine.compile_module(directory, module + "Stable", code) != [refine.axioms(qualified(module, "stable_graph"))]:
        raise ValueError(f"unexpected stack independence proof dependencies for {module}")


# A normal read takes one of four paths. A byte and a fatal error remain
# symbolic, including code zero. The second read can fail before HeapAlloc.
PATHS = ("Eof", "Byte", "Handle", "Pipe")


def arrival(module, case, cut, a, b):
    limit, failure = FAILURES[case]
    paths = {"Eof": ".eof", "Handle": ".error 38", "Pipe": ".error 109",
             "Fatal": ".error (e % 2^32)"}
    first = paths.get(a, ".byte (x % 256)")
    second = paths.get(b, ".byte (y % 256)")
    binders = " (x : Nat)" if a == "Byte" else ""
    if b == "Byte":
        binders += " (y : Nat)"
    if b == "Fatal":
        binders += " (e : Nat) (h38 : e % 2^32 ≠ 38) (h109 : e % 2^32 ≠ 109)"
    tactic = "cbv" if binders else "decide +kernel"
    return f"""import {module}Parsed
import PairFailures
import HandleCalls
{prelude(module)}
set_option cbv.maxSteps 50000000

theorem reached{a}{b}{binders} :
    PairReached parsed frame0 {cut} {limit} ({failure}) ({first}) ({second}) := by
  unfold PairReached
  apply exists_patch
  {tactic}
"""


def arrival_join(module, case, cut):
    limit, failure = FAILURES[case]
    args = f"PairReached parsed frame0 {cut} {limit} ({failure})"
    b_fatal = case == "pair_second_read"
    if b_fatal:
        second = "(e : Fin (2^32))"
        condition = "(h38 : e.val ≠ 38) (h109 : e.val ≠ 109)"
        sig = f"{args} a.input (.error e.val)"
        body = f"""
  suffices h : ∀ n : Nat, n % 2^32 ≠ 38 → n % 2^32 ≠ 109 →
      {args} a.input (.error (n % 2^32)) by
    specialize h e.val
    rw [Nat.mod_eq_of_lt e.isLt] at h
    exact h h38 h109
  intro n h38 h109
  exact read_passes (P := fun i => {args} i (.error (n % 2^32)))
    (reachedEofFatal n h38 h109) (fun x => reachedByteFatal x n h38 h109)
    (reachedHandleFatal n h38 h109) (reachedPipeFatal n h38 h109) a good
"""
    else:
        second = "(b : ReadEvent)"
        condition = "(next : b.value 7 ≠ none)"
        sig = f"{args} a.input b.input"
        body = f"""
  refine read_passes (P := fun i => {args} i b.input) ?_ ?_ ?_ ?_ a good
"""
        for path, value in zip(PATHS, (".eof", ".byte (x % 256)", ".error 38", ".error 109")):
            arg = " x" if path == "Byte" else ""
            start = "intro x\n    " if arg else ""
            body += f"""  · {start}exact read_passes (P := fun j => {args} ({value}) j)
      (reached{path}Eof{arg}) (reached{path}Byte{arg}) (reached{path}Handle{arg}) (reached{path}Pipe{arg}) b next
"""
    imports = "".join(f"import {module}{a}{b}\n" for a in PATHS for b in (("Fatal",) if b_fatal else PATHS))
    return imports + prelude(module) + f"""
theorem all_arrivals (a : ReadEvent) {second} (good : a.value 23 ≠ none) {condition} :
    {sig} := by{body}"""


def arrival_sources(module, case, arch):
    cut = CUT[arch]
    seconds = ("Fatal",) if case == "pair_second_read" else PATHS
    parts = {module + a + b: arrival(module, case, cut, a, b) for a in PATHS for b in seconds}
    return parts, arrival_join(module, case, cut)


def prove_arrivals(directory, pool, module, case, arch):
    parts, code = arrival_sources(module, case, arch)
    compile_parts(directory, pool, parts)
    if refine.compile_module(directory, module + "Arrivals", code):
        raise ValueError(f"unexpected prefix coverage output for {module}")


def conclusion(case, module, size):
    if case == "pair_second_read":
        title = case + "_fatal"
        events = "(a : ReadEvent) (e : Fin (2^32))"
        extra = "(h38 : e.val ≠ 38) (h109 : e.val ≠ 109)"
        second = ".error e.val"
        reached = "all_arrivals a e good h38 h109"
        agree = "(by intro i h; omega)"
    else:
        title = case + "_failure"
        events = "(a b : ReadEvent)"
        second = "b.input"
        reached = "all_arrivals a b good next"
        extra = "(next : b.value 7 ≠ none)\n    "
        if case == "pair_first_alloc":
            extra += "(failed : failsAt cfg 0 = true)"
            agree = "(first_fails cfg failed)"
        else:
            extra += "(allocated : failsAt cfg 0 = false) (failed : failsAt cfg 1 = true)"
            agree = "(second_fails cfg allocated failed)"
    code = f"import {module}Arrivals\nimport {module}Stable\nimport {module}Result\n" + prelude(module) + f"""
theorem {title} (cfg : Scenario) {events} (tail : List Input)
    (good : a.value 23 ≠ none) {extra} :
    Checks program {{cfg with input := a.input :: {second} :: tail}}
      ⟨[], 1, writeOutput cfg [] 0 [message], live⟩ :=
  pair_diagnostic parsed_eq root (by decide : 0 < {size}) closed stable_graph
    ({reached}) cfg tail {agree}

#print axioms {title}
"""
    return title, code


def conclude(directory, case, module, size):
    title, code = conclusion(case, module, size)
    if refine.compile_module(directory, module + "All", code) != [refine.axioms(qualified(module, title))]:
        raise ValueError(f"unexpected pair control dependencies for {case}")
    return title


def prove_normal(directory):
    for module in ("PairBytes", "PairNormalEof", "PairNormalHandle", "PairNormalPipe", "PairNonfatal"):
        expected = [refine.axioms("pair_normal")] if module == "PairNonfatal" else []
        if refine.compile_module(directory, module, writers.source(module)) != expected:
            raise ValueError(f"unexpected pair execution proof output for {module}")
    return "pair_normal"


def prove(directory, pool, arch, binary, graphs):
    controls = {"pair": prove_normal(directory)}
    for module in (*PATCH, "PairFailures", "StackUpdates", "HandleCalls"):
        if refine.compile_module(directory, module, writers.source(module)):
            raise ValueError(f"unexpected proof output from {module}")
    for case in FAILURES:
        frames, links = graphs[case]
        module = scope(case)
        if refine.compile_module(directory, module + "Parsed", parsed_source(module, arch, binary)):
            raise ValueError(f"unexpected parsed image output for {case}")
        prove_stable(directory, pool, module, arch, frames, links)
        prove_arrivals(directory, pool, module, case, arch)
        controls[case] = conclude(directory, case, module, len(links))
        print(f"{arch} {case} replayed for all preceding read values", flush=True)
    return controls


def coverage_source(controls):
    imports = "import PairCoverage\nimport PairNonfatal\nimport PairFirstReadFatal\n"
    imports += "".join(f"import {scope(case)}All\n" for case in FAILURES)
    proofs = ["@" + qualified(scope(case), controls[case])
              for case in ("pair", "pair_first_read", "pair_second_read", "pair_first_alloc", "pair_second_alloc")]
    cases = "\n    ".join(proofs)
    return imports + refine.PRELUDE + f"""
theorem pair_all (cfg : Scenario) (a b : ReadEvent) (tail : List Input) :
    Checks program {{cfg with input := a.input :: b.input :: tail}} (pairObservation cfg a b) :=
  pair_controls (file := program)
    {cases}
    cfg a b tail

#print axioms pair_all
"""


def verify_cases(directory, controls):
    if refine.compile_module(directory, "PairCoverage", writers.source("PairCoverage")):
        raise ValueError("unexpected proof output from PairCoverage")
    code = coverage_source(controls)
    if refine.compile_module(directory, "PairAll", code) != [refine.axioms("pair_all")]:
        raise ValueError("unexpected combined pair proof dependencies")
    controls["pair_all"] = "pair_all"


def control_sources(arch, binary, graphs, first_read):
    """Reconstruct every pair failure proof from the PE and response tables."""
    sources = {}
    controls = {"pair": "pair_normal", "pair_first_read": first_read}
    for case in FAILURES:
        frames, links = graphs[case]
        module = scope(case)
        sources[module + "Parsed"] = parsed_source(module, arch, binary)
        terminals, parts, stable = stable_sources(module, arch, frames, links)
        sources[module + "Terminals"] = terminals
        sources.update(parts)
        sources[module + "Stable"] = stable
        prefixes, arrivals = arrival_sources(module, case, arch)
        sources.update(prefixes)
        sources[module + "Arrivals"] = arrivals
        controls[case], sources[module + "All"] = conclusion(case, module, len(links))
    sources["PairAll"] = coverage_source(controls)
    return sources
