import HostCellMinimumCost

/-! Transport a checked time lower bound through the nested worker
    driver. Every successful return must pay the stated cost. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {a : Advice} {c z : Config Raw.Window}
    {m u : Mem} {n k need : Nat} {b : Raw.Budget}

def Ran (p : Schema.Program) (f : Func) (c : Config Raw.Window) (m : Mem)
    (z : Config Raw.Window) (u : Mem) :=
  ∃ fuel, Parser.run p f fuel c m = some (.returned z u)

theorem unfoldRun (ran : Parser.run p f (n+1) c m = some (.returned z u)) :
    ∃ v a, let e := Raw.step Raw.machine p root.budget a c
      effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m c.live.stack =
        .ok ⟨v,a,none⟩ ∧ e.status = .running ∧
      ((e.state.saved.length < c.saved.length ∧ z = e.state ∧ u = v) ∨
       Parser.run p f n e.state v = some (.returned z u)) := by
  rw [Parser.run] at ran
  simp only [Option.pure_def] at ran
  split at ran
  · cases ran
  split at ran <;> try contradiction
  rename_i v a eff
  split at ran <;> try contradiction
  rename_i live
  refine ⟨v,a,eff,live,?_⟩
  split at ran
  · rename_i fewer; cases ran; exact .inl ⟨fewer,rfl,rfl⟩
  · exact .inr ran

theorem monotone (p : Schema.Program) (b : Raw.Budget) (a : Advice) (c : Config Raw.Window) :
    c.ticks ≤ (Raw.step Raw.machine p b a c).state.ticks := by
  rw [Raw.step]
  cases c.live.stack with
  | nil => exact Nat.le_refl _
  | cons h tail =>
    cases h with
    | block w =>
      simp only [Raw.dispatch,Raw.fetch]
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_succ _
          · rw [(Raw.actionCost ..).2]
            exact Nat.le_succ _
    | loop l phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep]
      · split <;> exact Nat.le_succ _
      · split <;> try exact Nat.le_refl _
        split <;> exact Nat.le_refl _
      · exact Nat.le_refl _

theorem elapsed (ran : Parser.run p f n c m = some (.returned z u)) : c.ticks ≤ z.ticks := by
  induction n generalizing c m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨v,a,_,_,⟨_,rfl,_⟩|path⟩ := unfoldRun ran
    · exact monotone ..
    · exact Nat.le_trans (monotone ..) (ih path)

theorem lower (ok : cert p k need c.live.stack = true)
    (ran : Parser.run p f n c m = some (.returned z u)) :
    c.ticks + need ≤ z.ticks := by
  induction n generalizing c m need k with
  | zero => contradiction
  | succ n ih =>
    cases need with
    | zero => exact elapsed ran
    | succ need =>
      cases k with
      | zero => contradiction
      | succ k =>
        obtain ⟨v,a,_,live,path⟩ := unfoldRun ran
        have use (left : Nat) (next : Advance (cert p k) left c
              (Raw.step Raw.machine p root.budget a c).state)
            (charge : c.ticks + (need+1) = (Raw.step Raw.machine p root.budget a c).state.ticks + left) :
            c.ticks + (need+1) ≤ z.ticks := by
          rcases path with ⟨fewer,_,_⟩|out
          · rw [next.1] at fewer; exact (Nat.lt_irrefl _ fewer).elim
          · rw [charge]
            exact ih next.2 out
        rcases decrease (next := cert p k) (need := need) ok live with
          ⟨same,book⟩|⟨paid,rfl|bill⟩
        · exact use _ book (by omega)
        · rcases path with ⟨_,rfl,_⟩|out
          · omega
          · have := elapsed out; omega
        · exact use _ bill (by omega)

#print axioms lower
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
