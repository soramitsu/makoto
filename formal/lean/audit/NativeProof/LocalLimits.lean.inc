import LocalCapacity
import LocalFlags

/-!
The successful append and erase helpers test for an out-of-bounds
index. Replacement tests the opposite condition and uses a remainder
only in its fallback. A refusal returns before the append check.
-/
namespace NativeProof.LocalLimits
open LocalCapacity (Probe)
open LocalLive (Sample)
open LocalDrop (Free)
open LocalFlags (reservation)
open PlainDecision (choices casesBefore)
open HeaderPlan (Edit)
open TableReplay (Input inputs)

def row (insert : Bool) (hit : Option Nat) (len cap : Nat) (ok : Option Bool) : List Probe :=
  match hit with
  | some j =>
    if insert then [(31, j, len, if j < len then 1 else 0)]
    else [(32, j, len, if j ≥ len then 1 else 0)]
  | none =>
    if insert && ok == some true then [(28, len, cap, if len ≥ cap then 1 else 0)]
    else []

def plan : List (List Probe) :=
  (inputs.zip (choices.zip HeaderPlan.plan)).map fun (x,hit,e) =>
    row x.value.isSome hit e.len e.capacity (reservation e)

theorem indexed {n : Nat} {x : Input} {hit : Option Nat} {e : Edit}
    (action : inputs[n]? = some x) (found : choices[n]? = some hit)
    (edit : HeaderPlan.plan[n]? = some e) :
    plan[n]? = some (row x.value.isSome hit e.len e.capacity (reservation e)) := by
  have atRow : (inputs.zip (choices.zip HeaderPlan.plan))[n]? = some (x, hit, e) :=
    List.getElem?_zip_eq_some.mpr ⟨action, List.getElem?_zip_eq_some.mpr ⟨found, edit⟩⟩
  rw [plan, List.getElem?_map, atRow]
  rfl

-- This bound follows from the first match in the preceding chain.
theorem firstIndex {n j : Nat} {e : Edit}
    (edit : HeaderPlan.plan[n]? = some e) (hit : choices[n]? = some (some j)) : j < e.len := by
  have lengths : casesBefore.map (fun x => x.1.length) = HeaderPlan.plan.map Edit.len := by
    decide +kernel
  simp only [choices, List.getElem?_map, Option.map_eq_some_iff] at hit
  obtain ⟨x, prior, found⟩ := hit
  have same := congrArg (fun xs => xs[n]?) lengths
  simp only [List.getElem?_map, prior, edit, Option.map_some, Option.some.injEq] at same
  rw [← same]
  exact (SearchRead.found _ _ _ found).choose

-- Keep the post-reservation capacity. Replacing it by the incoming
-- capacity gives the opposite fault decision on all seven grants.
theorem ready {e : Edit} (mem : e ∈ HeaderPlan.plan) (grant : reservation e = some true) :
    e.growth.ok = true ∧ e.growth.cap = e.capacity ∧ e.len < e.capacity := by
  unfold reservation at grant
  split at grant
  next append =>
    have status := HeaderPlan.growth.2.2.2 e mem append
    rw [status] at grant ⊢
    have success : e.kind = 2 := by simpa using grant
    have valid := List.all_eq_true.mp HeaderPlan.growth.1 e mem
    simp only [Edit.valid, decide_eq_true_eq] at valid
    obtain ⟨_,room,_,_,full,_⟩ := valid
    refine ⟨by simp [success], rfl, ?_⟩
    unfold Edit.capacity Edit.target
    split
    · omega
    · split <;> omega
  next => contradiction

def position (j n : Nat) := if j < n then j else j % (n + if n = 0 then 1 else 0)

def Safe (p : Probe) : Prop :=
  let (fn, j, limit, taken) := p
  j < limit ∧
    ((fn = 31 ∧ taken = 1 ∧ position j limit = j) ∨ ((fn = 28 ∨ fn = 32) ∧ taken = 0))

theorem safe {n : Nat} {ps : List Probe} (active : plan[n]? = some ps) :
    ∀ p ∈ ps, Safe p := by
  simp only [plan, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_zip_eq_some] at active
  obtain ⟨⟨x,hit,e⟩, ⟨_,found,edit⟩,rfl⟩ := active
  cases hit with
  | none =>
    by_cases grant : reservation e = some true
    · have room := (ready (List.mem_of_getElem? edit) grant).2.2
      cases op : x.value.isSome <;> simp [row, grant, Safe, room, Nat.not_le.mpr room]
    · simp [row, grant]
  | some j =>
    have lt := firstIndex edit found
    cases op : x.value.isSome <;> simp [row, Safe, position, lt, Nat.not_le.mpr lt]

-- Match the byte offsets and widths of the affected transfers, including
-- zero-width moves. The preceding growth copy has its own range proof.
abbrev Access := Nat × Nat × Nat × Nat

def accesses : Probe → List Access
  | (28,i,_,_) => [(1,0,48*i,48)]
  | (31,i,n,_) =>
    let off := 48 * position i n + 24
    [(5,off,0,24), (2,0,off,24)]
  | (32,i,n,_) => [(3,48*i,0,48), (4,48*(i+1),48*i,48*(n-i-1))]
  | _ => []

def direct (op : TransferPlan.Op) : Option Access :=
  if op.kind = 0 then none else some (op.kind, op.srcOff, op.dstOff, op.owners.length * 24)

theorem transfers :
    plan.map (List.flatMap accesses) = TransferPlan.plan.map (List.filterMap direct) ∧
    (plan.flatten.flatMap accesses).length = 42 := by decide +kernel

theorem coverage :
    plan.length = 35 ∧ plan.flatten.length = 26 ∧
    plan.flatten.countP (·.1 == 28) = 10 ∧ plan.flatten.countP (·.1 == 31) = 6 ∧
    plan.flatten.countP (·.1 == 32) = 10 ∧
    (HeaderPlan.plan.filter fun e =>
      reservation e == some true && decide (e.len ≥ e.cap)).length = 7 := by decide +kernel

variable {calls : ArenaTrace.Groups} {stop : List Arena.Event}
  {ls : List (List Sample)} {fs : List (List Free)} {probes : List (List Probe)}

def expected (ls : List (List Sample)) := List.zipWith (· ++ ·) plan (LocalCapacity.trace ls)

structure Verified (calls : ArenaTrace.Groups) (stop : List Arena.Event)
    (ls : List (List Sample)) (fs : List (List Free)) (probes : List (List Probe)) : Prop where
  length : probes.length = 35
  totals : LocalCapacity.Totals ls
  frees : LocalCapacity.Bound calls stop ls fs
  each : ∀ (n : Nat) (r : LocalPlan.Row), LocalPlan.plan[n]? = some r →
    ∃ ps xs rs, plan[n]? = some ps ∧ ls[n]? = some xs ∧ fs[n]? = some rs ∧
      probes[n]? = some (ps ++ (LocalDrop.vectors xs).map LocalCapacity.sample) ∧
      (∀ p ∈ ps, Safe p) ∧ LocalDrop.payloads rs =
        ((LocalDrop.vectors xs).filter LocalCapacity.enabled).map LocalDrop.release

theorem verify (checked : LocalDrop.Verified ls fs) (live : LocalDrop.Bound calls stop ls fs)
    (observed : probes = expected ls) : Verified calls stop ls fs probes := by
  subst probes
  refine ⟨?_, LocalCapacity.totals checked, LocalCapacity.bind live, ?_⟩
  · simp [expected, LocalCapacity.trace, coverage.1, checked.totals.1]
  intro n r atRow
  obtain ⟨xs,rs,here,frees,exactRow,_⟩ := checked.each n r atRow
  have inPlan : n < plan.length := by
    rw [coverage.1, ← LocalPlan.totals.1]
    exact (List.getElem?_eq_some_iff.mp atRow).choose
  have reached := List.getElem?_eq_getElem inPlan
  refine ⟨_,xs,rs,reached,here,frees,?_,safe reached,LocalCapacity.ordered exactRow⟩
  rw [expected, List.getElem?_zipWith, reached, LocalCapacity.trace, List.getElem?_map, here]
  rfl

theorem controls :
    row true none 2 2 (some false) = [] ∧
    row true none 2 4 (some true) = [(28,2,4,0)] ∧
    row true none 2 2 (some true) = [(28,2,2,1)] ∧
    row false (some 2) 2 4 none = [(32,2,2,1)] ∧
    row true (some 2) 2 4 none = [(31,2,2,0)] ∧ position 2 2 = 0 := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``indexed
  checkNativeProofAxioms ``firstIndex
  checkNativeProofAxioms ``ready
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``transfers
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.LocalLimits
