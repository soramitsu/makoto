import HostCellContinuousSteps
import HostTimeAllowance

/-! Every completed worker action advances the Core clock. Bound
    the number of successful actions even on a never-ending tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

namespace Rounds

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {a u : Table} {n : Nat}

theorem elapsed {f : Func} {c z : Config} {m v : Mem}
    (h : Live Raw.machine eng p f b n c m z v) : c.ticks ≤ z.ticks := by
  induction h with
  | here => exact Nat.le_refl _
  | more _ _ ih => exact Nat.le_trans (Sequence.later _) ih

def Later (b : Raw.Budget) (t : Nat) (u : Table) :=
  (∃ q, u.tasks.read 2 = some (.live 14 q) ∧ t < q.ctrl.ticks ∧ q.ctrl.ticks ≤ b.steps) ∨
  (u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧ t + 7 ≤ b.steps)

theorem advances (h : Event p b a w u) : Later b w.ctrl.ticks u := by
  cases h with
  | @record n d proof =>
    obtain ⟨_,_,path⟩ := proof.path.path
    obtain ⟨_,_,_,_,t,_,_,_,paid,_,live⟩ := proof.recorded
    refine .inl ⟨back d t,live,?_,paid.limit⟩
    have le := elapsed path.live
    rw [paid.clock]
    omega
  | @increment n d x lookup _ _ _ _ live =>
    obtain ⟨_,_,_,_,_,_,_,_,path,_,_,_,_,_,_,_,time,bound⟩ := located lookup
    have le := elapsed path.live
    refine .inl ⟨_,live,?_,bound⟩
    change _ < d.after.ticks
    omega
  | @returned z ran done =>
    obtain ⟨_,_,time,limit,_⟩ := Continuous.returned ran
    exact .inr ⟨by rw [done]; rfl,by omega⟩

theorem finish (done : a.tasks.read 2 = some (.done 14 Raw.Full.unit)) :
    next p b a = none ∧ ∀ out, ¬ Choices.Chosen (model p b) a 2 out := by
  constructor
  · simp [next,done]
  · rintro out ⟨_,_,live,_⟩
    cases Option.some.inj (done.symm.trans live)

theorem bound (ok : trace p b (n+1) a = some u) (live : a.tasks.read 2 = some (.live 14 w)) :
    w.ctrl.ticks + (n+1) ≤ b.steps := by
  induction n generalizing a w with
  | zero =>
    rw [trace,Option.bind_eq_some_iff] at ok
    obtain ⟨v,go,_⟩ := ok
    obtain ⟨_,seen,h⟩ := (turn go).event
    cases Option.some.inj (seen.symm.trans live)
    rcases advances h with ⟨_,_,t,lt⟩|⟨_,t⟩ <;> omega
  | succ n ih =>
    rw [trace,Option.bind_eq_some_iff] at ok
    obtain ⟨v,go,more⟩ := ok
    obtain ⟨_,seen,h⟩ := (turn go).event
    cases Option.some.inj (seen.symm.trans live)
    rcases advances h with ⟨q,active,t,_⟩|⟨done,_⟩
    · have rest := ih more active
      omega
    · rw [trace,(finish done).1] at more
      contradiction

#print axioms advances
#print axioms bound
end Rounds

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
