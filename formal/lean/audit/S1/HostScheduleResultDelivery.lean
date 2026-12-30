import HostScheduleResultTrace

/-! In a live prefix, each saved result is in the very table that replays all
    task decisions. An immediate join delivers that value exactly once. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def valueAt (s : Pool V) (i : Nat) :=
  (s.rest.find? (fun t => t.status.id == i)).bind (fun t => t.status.result)

def Delivery (s : Pool V) (t : Table C V) :=
  ∀ i v, valueAt s i = some v →
    Recorded t i v ∧
    joinOrDetach s i true = answer (remove s i) (.data v) ∧
    joinOrDetach s i false = answer (remove s i) .unit ∧
    ∀ flag, valueAt (joinOrDetach s i flag) i = none

theorem delivers (stored : Held (Recorded t) s) : Delivery s t := by
  intro i v hit
  obtain ⟨task,found,result⟩ := Option.bind_eq_some_iff.mp hit
  have matched := List.find?_some found
  have id : task.status.id = i := beq_iff_eq.mp matched
  have seen := stored task (List.mem_of_find?_eq_some found) v result
  rw [id] at seen
  refine ⟨seen,by simp [joinOrDetach,found,result],by simp [joinOrDetach,found,result],?_⟩
  intro flag
  have gone : (remove s i).rest.find? (fun q => q.status.id == i) = none := by
    apply List.find?_eq_none.mpr
    intro q mem
    have ne := (List.mem_filter.mp mem).2
    simpa using ne
  simp [joinOrDetach,found,result,valueAt,answer,gone]

open Tasks.Selection.Terminal
variable [DecidableEq V] {bytes : List UInt8} {fid depth : Nat}

theorem projection (ok : check bytes depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let z := run cur p b c (initial cur p fid seed) xs
    ∃ entry ds t, Raw.beginAt cur p fid = some entry ∧ ds.length = 2 * xs.length ∧
      Replay (model cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧
      Accurate z t ∧ Delivery z.pool t ∧
      ∀ i, (∃ q, t.tasks.read i = some (.live 0 ⟨q,none⟩)) ↔ Pending (full z.pool) i := by
  obtain ⟨_,good,root⟩ := accepted ok
  obtain ⟨entry,begins⟩ := (definedAt (cur := cur)).mp root
  have start : Ready cur p (initial cur p fid seed : System C V) :=
    ready (b := b) (c := c) ok seed [] rfl
  have firstOK : Accurate (initial cur p fid seed) (first entry : Table C V) :=
    ⟨initialTable seed begins,by intro q mem; contradiction⟩
  obtain ⟨t,steps,matchAll⟩ := historyOf firstOK good start xs live
  obtain ⟨ds,size,trace⟩ := history steps
  have agreement := (registry ok seed xs live).2.1
  refine ⟨entry,ds,t,begins,size,trace,matchAll,delivers matchAll.2,?_⟩
  intro i
  simp only [liveSlot matchAll.1,← agreement,Option.isSome_iff_exists]

#print axioms delivers
#print axioms projection
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
