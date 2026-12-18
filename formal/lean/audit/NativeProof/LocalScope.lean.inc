import LocalTrace

/-!
Compare the address checks to the scopes extracted from the generated C
and the direct caller. The projection lists earlier objects for each new
local. It excludes references to fields and repeated observations of
an object. The actual path selects the pairs present in one call.
-/
namespace NativeProof.LocalScope
open LocalRoute (program Step)
open LocalPorts (endpoint Samples Data)
open LocalPlan (Row plan)
open LocalLive (Sample)
open Arena (State Event)
open PlainTrace (Frame)

def earlier : Nat → List Nat
@scopes@
  | _ => []

-- The key parameter at site 3 is a borrow on removal. Its address
-- repeats site 1 and therefore does not create a new object.
def together (r : Row) (i j : Nat) : Bool :=
  if (r.kind == 0 || r.kind == 4) && (i == 3 || j == 3) then false
  else (earlier j).contains i

def guarded (r : Row) (i j : Nat) : Bool :=
  decide (j ≤ endpoint r i ∧ i ≤ endpoint r j)

def sites (r : Row) := (program r).map Step.site

theorem agreement : ∀ r ∈ plan,
    (sites r).Pairwise (fun i j => together r i j = guarded r i j) := by
  decide +kernel

def pairs (r : Row) : List Nat → Nat
  | [] => 0
  | x::xs => (xs.filter (together r x)).length + pairs r xs

theorem inventory :
    (plan.map fun r => pairs r (sites r)).sum = 1425 ∧
    ((List.range 42).map fun j => (earlier j).length).sum = 155 := by
  decide +kernel

-- The save in the inner block overlaps the copy out, then expires.
-- The same distinction applies to the saved replacement value.
theorem inner :
    32 ∈ earlier 33 ∧ 33 ∈ earlier 35 ∧ 33 ∉ earlier 36 ∧
    11 ∈ earlier 13 ∧ 11 ∉ earlier 14 ∧ 25 ∈ earlier 27 ∧ 25 ∉ earlier 28 ∧
    23 ∈ earlier 24 := by decide +kernel

variable {s : State} {es : List Event} {r : Row} {f : Frame} {ops : Data} {xs : Samples}

theorem recorded (seen : LocalTrace.Reached s es r f ops xs) :
    xs.map Sample.site = sites r := by
  apply List.ext_getElem
  · simp [sites, seen.live.1]
  · intro i left right
    simp only [sites, List.length_map] at right
    obtain ⟨a, index, site, _⟩ := LocalEdges.reached seen.live (List.getElem?_eq_getElem right)
    obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp index
    simp only [sites, List.getElem_map, eq, site]

def Disjoint (r : Row) (a b : Sample) : Prop :=
  together r a.site b.site = true →
    a.addr + 24*a.words.length ≤ b.addr ∨ b.addr + 24*b.words.length ≤ a.addr

theorem separate (mem : r ∈ plan) (seen : LocalTrace.Reached s es r f ops xs) :
    xs.Pairwise (Disjoint r) := by
  have rule := agreement r mem
  rw [← recorded seen] at rule
  have actual := List.pairwise_map.mp rule
  have ports := seen.ports.2.2.2.2.2.2
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt common
  rw [List.pairwise_iff_getElem.mp actual i j hi hj lt] at common
  have both := of_decide_eq_true common
  have ok := List.pairwise_iff_getElem.mp ports i j hi hj lt
  rcases ok with early | late | gap
  · exact False.elim (Nat.not_lt_of_ge both.1 early)
  · exact False.elim (Nat.not_lt_of_ge both.2 late)
  · simpa only [Nat.mul_comm 24] using gap

def Verified (calls : ArenaTrace.Groups) (fs : List Frame) (ts : TransferOrigin.Stream)
    (ls : List Samples) : Prop :=
  ∀ (n : Nat) (data : Data), ts[n]? = some data →
    ∃ row samples s events frame, plan[n]? = some row ∧ ls[n]? = some samples ∧
      calls[n]? = some events ∧ fs[n]? = some frame ∧
      LocalTrace.Reached s events row frame data samples ∧ samples.Pairwise (Disjoint row)

theorem verify {calls : ArenaTrace.Groups} {fs : List Frame} {ts : TransferOrigin.Stream}
    {ls : List Samples} (ok : LocalTrace.Verified calls fs ts ls) :
    Verified calls fs ts ls := by
  intro n ops data
  obtain ⟨row,events,frame,samples,mid,here,atCall,atFrame,atSamples,_,seen⟩ := ok n ops data
  exact ⟨row,samples,mid,events,frame,here,atSamples,atCall,atFrame,seen,
    separate (List.mem_of_getElem? here) seen⟩

run_cmd do
  checkNativeProofAxioms ``agreement
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``inner
  checkNativeProofAxioms ``recorded
  checkNativeProofAxioms ``separate
  checkNativeProofAxioms ``verify

end NativeProof.LocalScope
