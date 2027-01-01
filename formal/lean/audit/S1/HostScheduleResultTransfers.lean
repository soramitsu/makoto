import HostScheduleResultRetention

/-! Handoff from an actual blocked join, including all later live steps. -/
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

def Handoff (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (x z : System C V) (j : Thread Unit V) (v : V) (fid n : Nat) (rest : List (Answer V)) :=
  Handed cur p b x z j v fid n ∧
    (Delivered z.pool j.status.id v ∨ UntilSelection cur p b c z j.status.id v rest)

theorem transfers (ok : check bytes depth fid = some p)
    (seed : Seed) (xs rest : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) xs = x)
    (now : x.pool.stop = .live) (seen : x.stack x.pool.current.id = some y)
    (worker : x.pool.current.id ≠ 1) (found : waitingFor x.pool = some j)
    (done : (event cur p b x.pool a y).status = .returned)
    (live : (run cur p b c (tick cur p b c x a) rest).pool.stop = .live) :
    Handoff cur p b c x (tick cur p b c x a) j a.value fid xs.length rest := by
  have wait := firstWaiter cur p b c fid seed xs arrived found
  have hand := handover ok seed xs arrived now seen worker found wait.2 done
  refine ⟨hand,?_⟩
  rcases hand.2.1 with ⟨got,_⟩ | pending
  · exact .inl ⟨by rw [got.1];rfl,by rw [got.1],got.2.1⟩
  have queued : Buffered (tick cur p b c x a).pool j.status.id a.value :=
    ⟨_,pending.1,rfl,wait.2,rfl,rfl⟩
  refine .inr (persistent ok seed (xs ++ [a]) rest ?_ queued live)
  simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact congrArg (fun w => tick cur p b c w a) arrived

#print axioms transfers
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
