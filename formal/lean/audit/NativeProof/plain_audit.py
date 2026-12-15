"""Connect the unmodified vector words and search operands to the same run's heap."""
import os
from pathlib import Path
import tempfile

from linked_goals import prove_module
import plain_capture
from retry_c import require


def cell(values):
    addr, ptr, length, cap = values
    return f"⟨{addr}, {ptr}, {length}, {cap}⟩"


def frame(table, query, header, ticks, order, probes, reads):
    # Preserve interleaving, including probes with no byte loads.
    require(len(ticks) == len(order) + 1, "wrong number of search timestamps")
    trace = []
    i = j = 0
    for kind in order:
        if kind == 0:
            ptr, length, cap, index, *key = probes[i]
            trace.append(f".probe {ptr} {length} {cap} {index} {cell(key)}")
            i += 1
        else:
            require(kind == 1, "unknown untagged operand")
            *key, offset, byte = reads[j]
            trace.append(f".read {cell(key)} {offset} {byte}")
            j += 1
    require(i == len(probes) and j == len(reads), "missing search observations")
    return f"⟨{table}, {cell(query)}, {cell(header)}, {ticks}, [{', '.join(trace)}]⟩"


def frames(record):
    columns = ("tables", "queries", "searches", "ticks", "order", "probes", "reads")
    rows = zip(*(record[k] for k in columns), strict=True)
    return "[\n    " + ",\n    ".join(frame(*row) for row in rows) + "]"


def placement(record, layout):
    if layout == "System":
        return ""
    delta = record["calls"][0][0][2] - plain_capture.STRIDE
    require(delta >= 0, "negative slab translation")
    if layout == "Reuse":
        return f"""
theorem slab :
    (ProvenanceObserved.expected 35).map (List.map (ArenaRelocate.shift {delta})) =
      some (calls.flatten ++ cleanup) := by decide +kernel

run_cmd checkNativeProofAxioms ``slab
"""
    require(layout == "Fresh", "unknown placement")
    return f"""
theorem slab :
    (PlainFresh.expected 35).map (List.map (ArenaRelocate.shift {delta})) =
      some (calls.flatten ++ cleanup) := by decide +kernel

theorem vacant : PlainFresh.Fresh (calls.flatten ++ cleanup) := by
  obtain ⟨es, n, here, done⟩ :=
    PlainFresh.relocated 35 (by decide) {delta} (by decide) (by decide)
  have same := slab
  rw [here, Option.map_some, Option.some.injEq] at same
  rw [← same]
  exact done.2.2.1

run_cmd do
  checkNativeProofAxioms ``slab
  checkNativeProofAxioms ``vacant
"""


def observation(record, layout, arena_proof):
    # These declarations include stack and heap addresses. They are checked in
    # a disposable project and are never copied to an exported history.
    return arena_proof(record, layout) + f"""
namespace {layout}

def frames : List PlainTrace.Frame := {frames(record)}

theorem searches :
    PlainTrace.check Arena.empty PlainPlan.rows calls frames = true := by decide +kernel

theorem schedule : PlainSchedule.check calls = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``searches
  checkNativeProofAxioms ``schedule
{placement(record, layout)}
end {layout}
"""


def raw_source(records, arena_proof):
    require(set(records) == {"System", "Reuse", "Fresh"}, "missing untagged run")
    return ("import PlainSchedule\nimport PlainFresh\nnamespace NativeProof.PlainCapture\n" +
            "".join(observation(records[name], name, arena_proof)
                    for name in ("System", "Reuse", "Fresh")) +
            "end NativeProof.PlainCapture\n")


def replay_source():
    evidence = "".join(f"""
theorem {name.lower()}Replay :
    PlainReplay.Verified {name}.calls {name}.cleanup {name}.frames :=
  PlainReplay.verify {name}.accepted {name}.schedule {name}.searches

run_cmd checkNativeProofAxioms ``{name.lower()}Replay
""" for name in ("System", "Reuse", "Fresh"))
    return ("import PlainCapture\nimport PlainReplay\nnamespace NativeProof.PlainCapture\n" +
            evidence + "end NativeProof.PlainCapture\n")


def check(work, sanitize, env, arena_proof):
    records = plain_capture.capture(work, sanitize)
    if env is None:
        return
    with tempfile.TemporaryDirectory(prefix="plain-search-lean-") as tmp:
        path = os.pathsep.join([tmp, str(work), env["LEAN_PATH"]])
        local = dict(env, LEAN_PATH=path)
        prove_module(Path(tmp), "PlainCapture", "", raw_source(records, arena_proof), local)
        prove_module(Path(tmp), "PlainExecution", "", replay_source(), local)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Lean and leanchecker checked untagged searches in three layouts with {mode}.", flush=True)
