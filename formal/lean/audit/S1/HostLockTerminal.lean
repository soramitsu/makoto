import HostLockExecution

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

open Simulation
variable [DecidableEq V] {C : Type} {cur : Raw.Cursor C} {p : Program}
    {b : Raw.Budget} {x : System C V} {bs : List UInt8} {fid depth : Nat}

theorem firstStop (active : x.pool.stop = .live) (xs : List (Answer V))
    (halt : (run cur p b c x xs).pool.stop ≠ .live) :
    ∃ before a after, xs = before ++ a::after ∧
      (run cur p b c x before).pool.stop = .live ∧
      run cur p b c x xs = tick cur p b c (run cur p b c x before) a := by
  induction xs generalizing x with
  | nil => exact (halt active).elim
  | cons a xs ih =>
    let y := tick cur p b c x a
    change (run cur p b c y xs).pool.stop ≠ .live at halt
    by_cases alive : y.pool.stop = .live
    · obtain ⟨front,msg,tail,eq,live,out⟩ := ih alive halt
      exact ⟨a::front,msg,tail,by simp [eq],live,out⟩
    · exact ⟨[],a,xs,rfl,active,stopped _ _ _ _ _ _ alive⟩

/-- Even when scheduling fails, replay the entire preceding trace
    and identify the last instruction on the selected stack. -/
theorem terminal (ok : check bs depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (halt : (run cur p b c (initial cur p fid seed) xs).pool.stop ≠ .live) :
    let start : System C V := initial cur p fid seed
    let z := run cur p b c start xs
    ∃ before a after entry ds t q, xs = before ++ a::after ∧
      Raw.beginAt cur p fid = some entry ∧
      Tasks.Selection.Terminal.Replay (model cur p b)
        (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧
      ds.length = 2 * before.length ∧
      let y := run cur p b c start before
      y.pool.stop = .live ∧ Matches y t ∧
      t.tasks.read y.pool.current.id = some (.live 0 ⟨q,none⟩) ∧
      y.stack y.pool.current.id = some q ∧ z = tick cur p b c y a ∧
      Checked a (command cur p q) z.pool := by
  intro start z
  obtain ⟨before,a,after,splitAt,live,last⟩ := firstStop rfl xs halt
  obtain ⟨entry,t,hit,steps,_,same,_⟩ := projection ok seed before live
  obtain ⟨ds,len,play⟩ := history steps
  obtain ⟨q,atStack⟩ := current (ready ok seed before live).1
  refine ⟨before,a,after,entry,ds,t,q,splitAt,hit,play,len,live,same,
    visible same atStack,atStack,last,?_⟩
  unfold z start
  rw [last]
  exact dispatched (invariant seed fid before) live a q atStack

#print axioms firstStop
#print axioms terminal
end Makoto.S1.Cooperative.Network.Registry.LockStack
