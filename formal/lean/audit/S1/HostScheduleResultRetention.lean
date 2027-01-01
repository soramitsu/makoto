import HostScheduleResultTransit
import HostRegistryJoinWait

/-! The queued value survives every live prefix until its owner is selected.
    At first handoff a blocked joiner has neither an old wake nor a result. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {bytes : List UInt8} {fid depth : Nat} {j : Thread Unit V} [DecidableEq V]
    {i : Nat} {v : V}

def UntilSelection (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (x : System C V) (i : Nat) (v : V) : List (Answer V) → Prop
  | [] => Buffered x.pool i v
  | a::xs =>
    let z := tick cur p b c x a
    Buffered x.pool i v ∧ i ≠ x.pool.current.id ∧
    (Delivered z.pool i v ∨ UntilSelection cur p b c z i v xs)

theorem persistent (ok : check bytes depth fid = some p)
    (seed : Seed) (before rest : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) before = x)
    (pending : Buffered x.pool i v)
    (live : (run cur p b c x rest).pool.stop = .live) :
    UntilSelection cur p b c x i v rest := by
  induction rest generalizing x before with
  | nil => exact pending
  | cons a xs ih =>
    have now : x.pool.stop = .live := by
      apply Classical.byContradiction
      intro stoppedNow
      rw [stopped _ _ _ _ _ _ stoppedNow] at live
      contradiction
    have backed : Backed x := by
      rw [← arrived]
      exact (registry ok seed before (cur := cur) (b := b) (c := c) (arrived.symm ▸ now)).1.1
    let z := tick cur p b c x a
    change (run cur p b c z xs).pool.stop = .live at live
    have next : z.pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    refine ⟨pending,notCurrent backed pending,?_⟩
    rcases carried (cur := cur) (p := p) (b := b) (c := c) (a := a) backed pending now next
      with buffered | delivered
    · refine .inr (ih (before ++ [a]) ?_ buffered live)
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact congrArg (fun w => tick cur p b c w a) arrived
    exact .inl delivered

theorem firstWaiter (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) xs = x)
    (found : waitingFor x.pool = some j) :
    j.status.wake = none ∧ j.status.result = none := by
  have clean := JoinWait.clean cur p b c fid seed xs
  rw [arrived] at clean
  unfold waitingFor at found
  have wait := List.find?_some found
  have joins : j.status.wait = .join x.pool.current.id := by simpa using wait
  have status := clean.1 j (List.mem_of_find?_eq_some found)
  simp only [Clean,joins] at status
  exact status

#print axioms persistent
#print axioms firstWaiter
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
