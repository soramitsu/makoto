"""Reobserve the flow fixture with one source edit per run and prove each failure."""

import json

import flow_terms


# Rows are one-based in Ukehi order. Check all changed digests separately
# from the open rows. Each counterexample is in that row's binder order.
CONTROLS = (
    ("Argument", b"n = prev(n)", b"n = prev(0)", "argument := some 0", [4, 5, 6],
     [(6, "main::drain#s5.precondition.1", [0, 0, 2, 1, 1])]),
    ("Stalled", b"n = 0;", b"n = 1;", "reset := 1", [4, 5],
     [(5, "main::drain#s1.termination.1", [0, 0, 1, 1, 0, 0, 0, 0, 1, 1])]),
    ("Exit", b"while n > 0", b"while n > 1", "stop := 1", [4, 5, 6, 7],
     [(7, "main::drain#s8.postcondition.1", [0, 0, 1, 0])]),
    ("Reset", b"n = 0;", b"n = 101;", "reset := 101", [4, 5],
     [(4, "main::drain#s1.invariant_preserved.1", [0, 0, 1, 1, 0, 0, 0, 0, 101, 101])]),
    ("Identity", b"x - 1", b"x - 0", "step := 0", [1, 2],
     [(2, "main::prev#s1.postcondition.1", [1, 1])]),
    ("Seed", b"seed <= 100", b"seed <= 101", "maxSeed := 101", [3, 4, 5, 6, 7],
     [(3, "main::drain#s1.invariant_entry.1", [101, 101])]),
    ("DoubleStep", b"x - 1", b"x - 2", "step := 2", [1, 2],
     [(1, "main::prev#s0.overflow.1", [1]), (2, "main::prev#s1.postcondition.1", [2, 0])]),
    ("Minimum", b"x > 0", b"x > 2", "minInput := 2", [1, 2, 6],
     [(6, "main::drain#s5.precondition.1", [0, 0, 2, 1, 1])]),
)
NAMES = ["Bridge.Controls.Stride.accepted"] + [
    f"Bridge.Controls.{name}.{theorem}"
    for name, *_, failures in CONTROLS
    for theorem in ["rejected", *(f"false_row_{row}" for row, _, _ in failures)]]


def compare_rows(baseline, info, changes):
    rows = zip(baseline["goals"], info["goals"], strict=True)
    changed = []
    for i, (old, new) in enumerate(rows, 1):
        if any(old[k] != new[k] for k in ("id", "class", "binders", "carriers")):
            raise ValueError(f"unexpected change of flow row {i}")
        if old["digest"] != new["digest"]:
            changed.append(i)
    if changed != changes or baseline["core"] == info["core"]:
        raise ValueError(f"expected changes to {changes}, observed {changed}")


def counterexample(info, row, name, values):
    g = info["goals"][row - 1]
    if name != g["id"] or len(values) != len(g["binders"]):
        raise ValueError(f"counterexample does not match {name}")
    return f"""
private def row{row} : Goal := {flow_terms.goal(g)}

theorem false_row_{row} :
    bad.goals[{row - 1}]? = some row{row} ∧ row{row}.id = {flow_terms.quote(name)} ∧ ¬ row{row}.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (fun i => ({values} : List Int)[i]?.getD 0)
  simp [row{row},Fits,FitsAt,Holds,Term.holds,Term.val] at witness
"""


def generate(directory, exe, work, src, spec, kamotsu, baseline):
    from production import observe, verify_release, tree

    text = """import FlowObserved
namespace Makoto.S1.Bridge.Controls
open Windows NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""
    # A step of two is safe when the helper contract is changed to match.
    stride = src.replace(b"x > 0", b"x > 1").replace(b"int - 1", b"int - 2").replace(b"x - 1", b"x - 2")
    raw, info = observe(exe, work, stride, spec, flow=True)
    compare_rows(baseline, info, [1, 2, 4, 5, 6])
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(stride, spec))
    text += f"""
namespace Stride
private def cfg : Config := {{ step := 2, contractStep := 2, minInput := 1 }}
private def source : J := {tree(json.loads(raw))}
private def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private def goals : Inventory := {flow_terms.inventory(info)}

theorem accepted : Checked bytes goals cfg ∧ bytes ≠ flowBytes ∧ goals.goals ≠ observed.goals := by
  have eq : emitted cfg = goals.goals := by core_refl
  refine ⟨from_bytes (j := source) (depth := 64) (by decide +kernel) (by core_refl)
    (by simp [Config.safe,cfg,wf]) eq (by decide +kernel) ?_,by decide +kernel,by decide +kernel⟩
  unfold goals
  flow_valid
end Stride
"""
    for name, old, new, cfg, changes, failures in CONTROLS:
        if src.count(old) != 1:
            raise ValueError(f"missing or repeated mutation site for {name}")
        candidate = src.replace(old, new, 1)
        raw, info = observe(exe, work, candidate, spec, flow=True)
        compare_rows(baseline, info, changes)
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(candidate, spec),
                           open_ids=tuple(goal_id for _, goal_id, _ in failures))
        text += f"""
namespace {name}
private def cfg : Config := {{ {cfg} }}
private def source : J := {tree(json.loads(raw))}
private def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private def bad : Inventory := {flow_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 source = some bytes := by decide +kernel
private theorem parsed : decodeFlow source = some (table cfg) := by core_refl
theorem emitted_exact : emitted cfg = bad.goals := by core_refl
private theorem formed : bad.wellFormed = true := by decide +kernel
"""
        for failure in failures:
            text += counterexample(info, *failure)
        row = failures[0][0]
        text += f"""
theorem rejected :
    CoreBytes.Projected bytes decodeFlow (table cfg) ∧ bytes ≠ flowBytes ∧
    bad.wellFormed = true ∧ emitted cfg = bad.goals ∧
    emitted cfg ≠ observed.goals ∧ ¬ Valid (emitted cfg) ∧
    ¬ Forward.AllGoals (program (table cfg)) := by
  have failed : ¬ Valid bad.goals :=
    fun ok => false_row_{row}.2.2 (ok _ (List.mem_of_getElem? false_row_{row}.1))
  have same : Matches (table cfg) bad :=
    ⟨(shape cfg).trans (congrArg some emitted_exact),formed⟩
  have safe : cfg.safe := by simp [Config.safe,cfg,wf]
  refine ⟨⟨64,source,encoded,parsed⟩,by decide +kernel,formed,emitted_exact,?_,
    by rw [emitted_exact]; exact failed,fun ok => failed ((generated_iff safe same).mpr ok)⟩
  rw [emitted_exact]
  decide +kernel
end {name}
"""
    text += "\nend Makoto.S1.Bridge.Controls\n"
    (directory / "FlowControls.lean").write_bytes(text.encode("utf-8"))
