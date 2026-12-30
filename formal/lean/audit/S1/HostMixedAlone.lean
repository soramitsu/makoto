import HostMixedDifferences

/-! A task number is never recycled. Up to the first granted
    spawn every live selection is therefore the parent, even after
    refusals or allocations. This fact needs no safety assumption. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


open Mutex.Accept.Choices (Solo)
variable {v : Mutex.Start} {t : Mutex.Table}

def Alone : PoolState emptyObs → Prop
  | .running r => 2 ≤ r.tasks.next ∧ (r.tasks.next = 2 → ∃ q, Solo r q)
  | _ => True

theorem selected (only : Solo r v) (live : r.tasks.read i = some (.live tag q)) :
    i = 1 ∧ tag = 10 ∧ q = v := by
  by_cases main : i = 1
  · subst i
    cases Option.some.inj (live.symm.trans only.1)
    exact ⟨rfl,rfl,rfl⟩
  rw [only.2 i main] at live
  contradiction

theorem growing {act : Mutex.Act} (fire : Tasks.Fire m r i tag act (.running t)) :
    r.tasks.next ≤ t.tasks.next := by
  cases fire with
  | spawnYes => exact Nat.le_succ _
  | _ => exact Nat.le_refl _

theorem stays {act : Mutex.Act} (only : Solo r q)
    (fire : Tasks.Fire m r 1 10 act (.running t)) (equal : r.tasks.next = t.tasks.next) :
    ∃ v, Solo t v := by
  cases fire with
  | next | host | spawnNo | newCell | intoInner | withLock | atomic => exact ⟨_,only.resume _⟩
  | finish worker => exact False.elim (worker rfl)
  | spawnYes =>
    change r.tasks.next = r.tasks.next+1 at equal
    omega
  | @join j _ _ _ done =>
    by_cases eq : j = 1
    · subst j
      rw [only.1] at done
      cases done
    rw [only.2 j eq] at done
    contradiction

theorem alone (path : Tasks.Reachable m (Tasks.initial 10 q) x) : Alone x := by
  induction path with
  | refl => exact ⟨Nat.le_refl _,fun _ => ⟨_,Rounds.soloFirst q⟩⟩
  | @step before after _ step ih =>
    cases step with
    | @schedule r i tag v _ live fire =>
      cases after with
      | exit | fault => trivial
      | running t =>
        obtain ⟨bound,old⟩ := ih
        have increase := growing fire
        refine ⟨Nat.le_trans bound increase,?_⟩
        intro size
        obtain ⟨u,only⟩ := old (by omega)
        obtain ⟨rfl,rfl,rfl⟩ := selected only live
        exact stays only fire (by omega)

#print axioms selected
#print axioms growing
#print axioms stays
#print axioms alone
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
