"""Check a second, full-range word program using the general flow rules."""

import json

import flow_controls
import flow_terms


NAMES = [f"Bridge.Accumulator.{name}" for name in
         ("projected", "allowed", "matched", "observed_valid", "accepted", "result")]
CONTROLS = ["Bridge.Accumulator.Control.false_row_4", "Bridge.Accumulator.Control.rejected"]


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def ds : Table := (decodeFlow witness).getD []
def observed : Inventory := {flow_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : decodeFlow witness = some ds := by core_refl

theorem projected : CoreBytes.Projected bytes decodeFlow ds := ⟨64,witness,encoded,parsed⟩
theorem allowed : Total.allowed ds = true := by core_refl
theorem matched : Matches ds observed := ⟨by core_refl,by decide +kernel⟩
"""


ACCEPT = """
theorem observed_valid : Valid observed.goals := by
  unfold observed
  flow_valid

theorem accepted : ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) :=
  Total.released projected allowed matched observed_valid

theorem extended : ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) :=
  Extended.released projected (by core_refl) ⟨by core_refl,matched.printed⟩ observed_valid

-- Pin the contract of the procedure at position six directly on the decoded
-- table. There is no independent model of its body or its loop.
private theorem input :
    ((program ds).lookup 6).pre = fun s =>
      ∃ xs, s = initial xs ∧ xs.length = 1 ∧ (∀ x ∈ xs, wf x) ∧ clauses s none [] := by
  core_refl

private theorem output :
    ((program ds).lookup 6).post = fun s _ v =>
      wf v ∧ clauses s (some v) [.binary .eq .result (.reg 0)] := by
  core_refl

theorem result {q : Table} (decoded : CoreBytes.Projected bytes decodeFlow q)
    (x : Int) (range : wf x) :
    let p := program q
    Terminates p (p.lookup 6).body (initial [x]) ∧
    (∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret x) g ∧ g) ∧
    ∀ v, (∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret v) g) ↔ v = x := by
  cases projected.unique decoded
  have ready : ((program ds).lookup 6).pre (initial [x]) := by
    rw [input]
    exact ⟨[x],rfl,rfl,by simpa using range,by simp [clauses]⟩
  have value {t v} (postcond : ((program ds).lookup 6).post (initial [x]) t v) : v = x := by
    rw [output] at postcond
    have eq := (postcond.2 _ List.mem_cons_self).2
    simpa [eval,compute,initial] using eq
  have ok := accepted ds projected
  obtain ⟨term,t,v,g,run,checked,postcond⟩ := ok.total _ _ ready (total _ _)
  have returned := value postcond
  subst v
  refine ⟨term,⟨t,g,run,checked⟩,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨u,h,exec⟩
    obtain ⟨w,same,spec⟩ := (ok.safe _ _ ready _ _ _ exec).2.resolve_left (by simp)
    cases same
    exact value spec
  · rintro rfl
    exact ⟨t,g,run⟩
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    src = (HERE / "accumulate/main.mkt").read_bytes()
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    raw, info = observe(exe, work, src, spec, flow=True, flow_count=9)
    if info["core"] != "sha256:391e5c785516a2801cdd0cd4a5d16e84e4d51a4ed1e74f0167340d46e5a4f11a":
        raise ValueError("unexpected accumulator Core identity")
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(src, spec))
    text = """import FlowExtended
namespace Makoto.S1.Bridge.Accumulator
open Windows NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""
    text += evidence(raw, info) + ACCEPT
    if controls:
        before = b"total = add(total, 1);"
        if src.count(before) != 1:
            raise ValueError("missing or repeated accumulator call")
        candidate = src.replace(before, b"total = add(total, 0);")
        altered, goals = observe(exe, work, candidate, spec, flow=True, flow_count=9)
        flow_controls.compare_rows(info, goals, [4, 5, 6, 8])
        name = "main::accumulate#s2.invariant_preserved.1"
        if kamotsu is not None:
            verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(name,))
        text += "\nnamespace Control\n" + evidence(altered, goals)
        # At seed two the first call leaves total at zero while left decreases.
        values = [2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
        text += "\nprivate abbrev bad := observed\n" + flow_controls.counterexample(goals, 4, name, values)
        text += """
theorem rejected :
    CoreBytes.Projected bytes decodeFlow ds ∧ Total.allowed ds = true ∧ Matches ds observed ∧
    bytes ≠ Accumulator.bytes ∧ observed.goals ≠ Accumulator.observed.goals ∧
    ¬ Valid observed.goals ∧ ¬ Matches ds Accumulator.observed := by
  have failed : ¬ Valid observed.goals :=
    fun ok => false_row_4.2.2 (ok _ (List.mem_of_getElem? false_row_4.1))
  refine ⟨projected,allowed,matched,by decide +kernel,by decide +kernel,failed,?_⟩
  intro wrong
  apply failed
  rw [matched.unique wrong]
  exact observed_valid
end Control
"""
    text += "\nend Makoto.S1.Bridge.Accumulator\n"
    (directory / "Accumulator.lean").write_bytes(text.encode("utf-8"))
    print(f"Observed {info['core']} with {len(raw)} bytes and nine accumulator goals", flush=True)
