import HostCellContinuousTime

/-! Compose successful selected worker turns. Include all possible
    scheduler results of the final step, including terminal faults. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

namespace Rounds

variable {p : Schema.Program} {b : Raw.Budget} {a u : Table} {n : Nat}
    {bs : List UInt8} {chain : Chain}

inductive History (p : Schema.Program) (b : Raw.Budget) : Nat → Table → Table → Prop where
  | here {a : Table} : History p b 0 a a
  | more {n : Nat} {a v u : Table} : Turn p b a v → History p b n v u → History p b (n+1) a u

def Selected (m : Mutex.Machine) : Nat → Table → Choices.State → Prop
  | 0,a,out => out = .running a
  | 1,a,out => Choices.Chosen m a 2 out
  | n+2,a,out => ∃ v, Choices.Chosen m a 2 (.running v) ∧ Selected m (n+1) v out

structure Replay (p : Schema.Program) (b : Raw.Budget) (n : Nat) (a u : Table) : Prop where
  history : History p b n a u
  actual : ∀ out, Selected (model p b) n a out ↔ out = .running u
  extendsPath : ∀ r, Tasks.Reachable (model p b) r (.running a) →
    Tasks.Reachable (model p b) r (.running u)
  other : ∀ j, j ≠ 2 → u.tasks.read j = a.tasks.read j

theorem play (ok : trace p b n a = some u) : Replay p b n a u := by
  induction n generalizing a with
  | zero =>
    rw [trace] at ok
    cases ok
    exact ⟨.here,fun _ => Iff.rfl,fun _ h => h,fun _ _ => rfl⟩
  | succ n ih =>
    rw [trace,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,more⟩ := ok
    have first := turn h
    have next := ih more
    refine ⟨.more first next.history,?_,?_,fun j ne => (next.other j ne).trans (first.other j ne)⟩
    · intro out
      cases n with
      | zero =>
        rw [trace] at more
        cases more
        exact first.actual out
      | succ n =>
        rw [Selected]
        constructor
        · rintro ⟨other,chosen,suffix⟩
          cases (first.actual _).mp chosen
          exact (next.actual _).mp suffix
        · rintro rfl
          exact ⟨v,(first.actual _).mpr rfl,(next.actual _).mpr rfl⟩
    · intro r before
      obtain ⟨_,_,live,fire⟩ := (first.actual _).mpr rfl
      exact next.extendsPath _ (.step before (.schedule live fire))

open Nested.After

theorem fromBytes (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (Accept.back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧
        ∀ total tape n u, let start := beginWorker total w tape
          let active := a.resume 2 14 start
          trace p total (n+1) active = some u →
          Replay p total (n+1) active u ∧
          Tasks.Reachable (model p total) (.running active) (.running u) ∧
          w.ctrl.ticks + (n+1) ≤ total.steps ∧ u.tasks.read 1 = a.tasks.read 1 := by
  obtain ⟨same,launch,z,child,w,accept,l,r,both⟩ := PostCount.fromBytes inspected ok
  refine ⟨same,launch,z,child,w,accept,l,r,?_⟩
  intro a either
  obtain ⟨path,current,_⟩ := both a either
  refine ⟨path,current,?_⟩
  intro total tape n u start active ran
  have replay := play ran
  have live : active.tasks.read 2 = some (.live 14 start) := rfl
  exact ⟨replay,replay.extendsPath _ .refl,bound (w := start) ran live,replay.other 1 (by decide)⟩

#print axioms play
#print axioms fromBytes
end Rounds

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
