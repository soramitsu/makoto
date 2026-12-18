import LocalPlan
import HeaderTrace

/-!
Inputs for the control projection. Read the operation from the input,
recover the search result from probes and byte comparisons, and read
the growth result at the pointer assignment. A reservation with spare
capacity still produces a status, even though it makes no allocation.
-/
namespace NativeProof.LocalFlags
open TableReplay (Input inputs)
open PlainTrace (Frame)
open PlainDecision (choices recorded result casesBefore)
open HeaderPlan (Edit)
open HeaderTrace (Write Capture)

structure Flags where
  insert : Bool
  hit : Bool
  ok : Option Bool
  deriving Repr, DecidableEq

def Flags.valid (x : Flags) := x.ok.isSome == (x.insert && !x.hit)

-- Keep malformed inputs outside the five routes of LocalPlan.
def Flags.kind : Flags → Nat
  | ⟨false, false, none⟩ => 0
  | ⟨true, false, some false⟩ => 1
  | ⟨true, false, some true⟩ => 2
  | ⟨true, true, none⟩ => 3
  | ⟨false, true, none⟩ => 4
  | _ => 5

def reservation (e : Edit) : Option Bool :=
  if e.kind = 1 ∨ e.kind = 2 then some e.growth.ok else none

def flags : List Flags :=
  (inputs.zip (choices.zip HeaderPlan.plan)).map fun (i, hit, e) =>
    ⟨i.value.isSome, hit.isSome, reservation e⟩

theorem lengths : flags.length = LocalPlan.plan.length := by decide +kernel

theorem inventory :
    flags.all Flags.valid = true ∧ flags.map Flags.kind = LocalPlan.plan.map LocalPlan.Row.kind ∧
    (flags.filterMap Flags.ok).length = 15 ∧ (flags.filter (·.ok == some true)).length = 10 := by
  decide +kernel

theorem agreement {n : Nat} {r : LocalPlan.Row} (atRow : LocalPlan.plan[n]? = some r) :
    ∃ x, flags[n]? = some x ∧ x.kind = r.kind ∧ x.valid = true := by
  have same := congrArg (fun xs => xs[n]?) inventory.2.1
  simp only [List.getElem?_map, atRow, Option.map_some, Option.map_eq_some_iff] at same
  obtain ⟨x, here, kind⟩ := same
  exact ⟨x, here, kind, List.all_eq_true.mp inventory.1 x (List.mem_of_getElem? here)⟩

-- Distinguish a skipped growth call from failure. Only one status word
-- can be produced, at the assignment to the bucket pointer (site 1).
def status (ws : List Write) : Option (Option Bool) :=
  match (ws.filter (·.site == 1)).map Write.ok with
  | [] => some none
  | [0] => some (some false)
  | [1] => some (some true)
  | _ => none

def read (i : Input) (f : Frame) (c : Capture) : Option Flags := do
  let hit ← result (recorded f)
  let ok ← status c.writes
  let x : Flags := ⟨i.value.isSome, hit.isSome, ok⟩
  guard x.valid
  return x

theorem growth {e : Edit} (mem : e ∈ HeaderPlan.plan) (p old : Nat) (fresh : Option Nat) :
    status (HeaderTrace.expected e p old fresh) = some (reservation e) := by
  have matched := HeaderPlan.growth.2.2.2 e mem
  by_cases denied : e.kind = 1
  · rw [reservation, if_pos (.inl denied), matched (.inl denied), HeaderTrace.expected, if_pos denied]
    simp [denied, status]
  by_cases passed : e.kind = 2
  · rw [reservation, if_pos (.inr passed), matched (.inr passed), HeaderTrace.expected,
      if_neg denied, if_pos passed]
    by_cases h : e.fresh = 0 <;> simp [h, passed, status]
  rw [reservation, if_neg (show ¬(e.kind = 1 ∨ e.kind = 2) by omega),
    HeaderTrace.expected, if_neg denied, if_neg passed]
  split <;> rfl

def Verified (fs : List Frame) (cs : List Capture) : Prop :=
  ∀ (n : Nat) (x : Flags), flags[n]? = some x → ∃ i f c,
    inputs[n]? = some i ∧ fs[n]? = some f ∧ cs[n]? = some c ∧ read i f c = some x

theorem verify {table : Nat} {calls : ArenaTrace.Groups} {fs : List Frame}
    {ts : List (List TransferRange.Sample)} {cs : List Capture}
    (scans : (fs.map recorded).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2))
    (headers : HeaderTrace.Verified table calls fs ts cs) : Verified fs cs := by
  intro n x active
  have valid := List.all_eq_true.mp inventory.1 x (List.mem_of_getElem? active)
  simp only [flags, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_zip_eq_some] at active
  obtain ⟨⟨i, hit, e⟩, ⟨atInput, atHit, atEdit⟩, rfl⟩ := active
  obtain ⟨_, _, f, _, c, _, _, atFrame, _, atHeader, row, _⟩ := headers n e atEdit
  refine ⟨i, f, c, atInput, atFrame, atHeader, ?_⟩
  have choice := scans.trans (PlainDecision.decisions.2.symm.trans PlainDecision.decisions.1)
  have answer := congrArg (fun xs => xs[n]?) choice
  simp only [List.getElem?_map, atFrame, atHit, Option.map_some, Option.some.injEq] at answer
  obtain ⟨_, _, _, _, _, _, _, _, _, _, writes, _⟩ := row
  rw [read, answer, writes, growth (List.mem_of_getElem? atEdit)]
  simp [guard, valid]

theorem controls :
    let w : Write := ⟨1, 0, 0, 8, 0, 1⟩
    status [] = some none ∧ status [w] = some (some true) ∧
    status [{w with ok := 0}] = some (some false) ∧
    status [{w with ok := 2}] = none ∧ status [w,w] = none ∧
    Flags.valid ⟨true, false, none⟩ = false ∧
    Flags.valid ⟨false, false, some false⟩ = false ∧
    Flags.valid ⟨true, true, some true⟩ = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``lengths
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``agreement
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.LocalFlags
