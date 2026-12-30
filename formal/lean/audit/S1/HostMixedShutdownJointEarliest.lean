import HostMixedShutdownJointBefore
import HostMixedShutdownJointMaximal

/-! A failed prefix check witnesses a real replay, including the
    possibility of a response missing at the initial state. Choose
    a shortest such replay. A successful check accounts for every
    ordinary fault and every maximal schedule within its depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

def Earliest (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (ks : List Turn) (u : Signal.Joint) (added : Nat) :=
  replay p level minimum slice worker m j ks = some (u,added) ∧
    (¬ Signal.Tree.Ready p worker (clock level minimum slice u) m u) ∧
    ∀ ls t a, replay p level minimum slice worker m j ls = some (t,a) → ls.length < ks.length →
      Signal.Tree.Ready p worker (clock level minimum slice t) m t

theorem shortest (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    before p level minimum slice worker m n j = false ↔
      ∃ (ks : List Turn) (u : Signal.Joint) (added : Nat), ks.length < n ∧ Earliest p level minimum slice worker m j ks u added := by
  classical
  constructor
  · induction n with
    | zero => intro fail; contradiction
    | succ n ih =>
      intro fail
      cases prev : before p level minimum slice worker m n j with
      | false =>
        obtain ⟨ks,u,added,len,bad⟩ := ih prev
        exact ⟨ks,u,added,Nat.lt_succ_of_lt len,bad⟩
      | true =>
        have bad : ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
            ks.length < n+1 ∧ ¬ Signal.Tree.Ready p worker (clock level minimum slice u) m u := by
          apply Classical.byContradiction
          intro none
          have pass : before p level minimum slice worker m (n+1) j = true := by
            apply (exactPrefix origin law paid).mpr
            intro ks u added hit len
            exact Classical.byContradiction fun fail => none ⟨ks,u,added,hit,len,fail⟩
          rw [pass] at fail
          contradiction
        obtain ⟨ks,u,added,hit,len,miss⟩ := bad
        refine ⟨ks,u,added,len,hit,miss,?_⟩
        exact fun _ _ _ run short => (exactPrefix origin law paid).mp prev _ _ _ run
          (Nat.lt_of_lt_of_le short (Nat.le_of_lt_succ len))
  rintro ⟨ks,u,added,len,hit,miss,_⟩
  cases pass : before p level minimum slice worker m n j with
  | false => rfl
  | true => exact False.elim (miss ((exactPrefix origin law paid).mp pass _ _ _ hit len))

theorem scheduledPrefixes (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    before p level minimum slice worker m n j = true ↔
      ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
        ks.length < n →
          let b := clock level minimum slice u
          Signal.Tree.Ready p worker b m u ∧ Signal.Tree.Explained p worker b m u ∧
          (Maximal p level minimum slice worker m u → Signal.Tree.Ends p b m u) := by
  rw [exactPrefix origin law paid]
  constructor
  · intro pass ks u added hit len
    have ready := pass ks u added hit len
    exact ⟨ready,Signal.Tree.reasons origin ready,finalState origin ready⟩
  exact fun checked ks u added hit len => (checked ks u added hit len).1

#print axioms shortest
#print axioms scheduledPrefixes
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
