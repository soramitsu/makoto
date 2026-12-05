"""Check progress, slice bounds and a reachable nonterminating branch in the linked array writer."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.array_read_progress import named_core
from release.array_write_trace import Row
from release.container_arrays import write_paths
from utf8 import Routine


CORE = "d1f5d3bcefc1ba4de153c25056eae077648858abf8beff2c909c4dd8863140b7"
CODE = "e7dbaf2268a25ea2f49a65c14fbb2f65f8030005852d85f7d2028a69d2862659"
LAYOUTS = ("fixed", "compact", "dense")


def run(image, core, out):
    functions = [
        f
        for f in core["fns"]
        if f["name"]["module"] == "payload"
        and f["name"]["name"] in ("array_stride", "put_le", "write_array")
    ]
    types = [
        t
        for t in core["types"]
        if any(
            t.get(k, {}).get("name", {}).get("name") in ("Layout", "Option") for k in ("Enum", "Struct")
        )
    ]
    subset = sha(
        json.dumps(named_core(core, [functions, types]), sort_keys=True, separators=(",", ":")).encode()
    )
    require(subset == CORE, "array writer, stride or header writer Core changed")
    (index,) = [
        i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "payload", "name": "write_array"}
    ]
    address, raw = image.core_entries(core)[index]
    require(sha(raw) == CODE, "array writer machine body changed")
    r = Routine(address, raw)
    require(
        write_paths(r) == [[1, 0, 0, 0, 0, 0, 0, 0, None], [1, None], [None]],
        "incorrect header and payload plan",
    )
    ins = words(raw)
    require(len(ins) == 153 and ins[59] == 0x54FFFF23, "missing Dense B.LO backedge")
    mutant = ins.copy()
    mutant[59] &= ~(0x7FFFF << 5)
    rows = [
        Row(ins, l, k).collect()
        for l in range(3)
        for k in ("start", "capacity", "empty", "begin", "last", "more")
    ]
    rows.extend(Row(mutant, 2, k).collect(True) for k in ("enterSpin", "spin"))
    source = [
        (HERE / "array_write_progress.lean.inc").read_text(),
        (HERE / "array_write_progress_machine.lean.inc").read_text(),
        "namespace Norito.Release.ArrayWriteProgress",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 4000000",
        f"def linked : Array Nat := #{ins}",
        f"def changed : Array Nat := linked.set! 59 {mutant[59]}",
        "def decoded (ws : Array Nat) (b : Branch) := (if b = .direct then ws == linked else ws == changed) && valid ws b",
        "theorem original : decoded linked .direct = true := by decide +kernel",
        "theorem changedDecoded : decoded changed .self = true := by decide +kernel",
    ]
    proofs = []
    checked_words = set()
    for j, row in enumerate(rows):
        arm = {
            "start": ".badStart",
            "capacity": ".badCount",
            "empty": ".empty",
            "begin": f".begin_ .{LAYOUTS[row.layout]}",
            "last": f".item .{LAYOUTS[row.layout]} true",
            "more": f".item .{LAYOUTS[row.layout]} false",
            "enterSpin": ".enterSpin",
            "spin": ".spin",
        }[row.name]
        to = "none" if row.pc is None else f"some {row.pc}"
        source += [
            row.lemma(j),
            f"theorem trace{j} : ({arm} : Arm).trace = {row.pcs} ∧ ({arm} : Arm).dest = {to} := by decide +kernel",
        ]
        proofs.append(f"effects{j}")
        checked_words.update(row.pcs)
    source += [
        f"def allEffects := {' ∧ '.join(proofs)}",
        f"theorem nativeEffects : allEffects := ⟨{','.join('proved' + str(i) for i in range(len(rows)))}⟩",
        """
theorem nativeFinishes (a : Args) : decoded linked .direct = true ∧ allEffects ∧
    ∃ n, NativeRuns linked .direct a .entry n (expected a) ∧ n ≤ 50*a.count.toNat+41 := by
  obtain ⟨n,run,bound⟩ := allReturns a
  have graph : valid linked .direct = true := by simpa [decoded] using original
  exact ⟨original,nativeEffects,n,nativeOfRuns graph run,bound⟩

theorem reachableMutation : decoded changed .self = true ∧
    advance .self witness .entry = (.begin_ .dense,.next (.body 0)) ∧
    advance .self witness (.body 0) = (.enterSpin,.next .spinning) ∧
    advance .self witness .spinning = (.spin,.next .spinning) ∧
    follows changed (some 59) [59] = true := by decide +kernel

theorem mutationNeverReturns {n v} : ¬NativeRuns changed .self witness .entry n v :=
  fun r => spinsFromEntry (runsOfNative r)

end Norito.Release.ArrayWriteProgress
open Lean Norito.Release.ArrayWriteProgress in
run_cmd do
  for n in [``nativeFinishes,``nativeEffects,``recordLoans,``guardBounds,``reachableMutation,``mutationNeverReturns] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unapproved dependency {a}"
#print axioms Norito.Release.ArrayWriteProgress.nativeFinishes
#print axioms Norito.Release.ArrayWriteProgress.mutationNeverReturns
""",
    ]
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    proof = compile_module(out, "ArrayWriteProgress", "\n".join(source), [out])
    report = dict(
        image_sha256=sha(image.data),
        entry="payload::write_array",
        pc=address,
        core_bound=subset,
        machine_sha256=sha(raw),
        words=len(ins),
        reachable_distinct_words=len(checked_words),
        strides=[9, 2, 1],
        theorem="Norito.Release.ArrayWriteProgress.nativeFinishes",
        proof_sha256=proof,
        olean_sha256=sha((out / "ArrayWriteProgress.olean").read_bytes()),
        instruction_bound="50*input_count+41",
        row_instructions={
            l: {
                "entry": len(rows[6 * i + 3].pcs),
                "more": len(rows[6 * i + 5].pcs),
                "last": len(rows[6 * i + 4].pcs),
            }
            for i, l in enumerate(LAYOUTS)
        },
        mutation=dict(
            pc=address + 4 * 59,
            original=ins[59],
            replacement=mutant[59],
            witness="Dense, start=0, capacity=count=1",
        ),
        property="Returns None without buffer access on either rejection; otherwise returns Some(start+count*stride). Every record reads one input byte within its slice and writes its header and payload within the output slice.",
        domain="All u64 cursors, output capacities and input counts, every typed layout, arbitrary input bytes and initial output, valid nonwrapping disjoint data and descriptor loans, 32 bytes of valid ABI stack.",
    )
    write_json(out / "array-write-progress.json", report)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for field in ("image", "core", "out"):
        p.add_argument("--" + field, type=Path, required=True)
    a = p.parse_args()
    print(run(Image(a.image), json.loads(a.core.read_bytes()), a.out)["theorem"])
