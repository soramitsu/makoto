import HostMixedShallowEffect

/-! A successful step at the smaller depth has identical raw control
    and restores synchronization of the value stack and the Core
    stack. Only the currently selected oracle bit and host reply are
    needed to use the one-step depth theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

open HostReserve.VC (snapshot localStep strip)

theorem control (ok : checked p = true) (sync : Calls.Synced u c l.host.calls)
    (ran : effectAt Raw.machine (engine obs o) p f l c.live.stack = .ok a) :
    Raw.step Raw.machine p {u with depth := u.depth+1} a.advice c =
      Raw.step Raw.machine p u a.advice c ∧
    (Calls.shape p a.data.host.calls = true →
      (Raw.step Raw.machine p u a.advice c).status = .running → a.result = none →
      Calls.Synced u (Raw.step Raw.machine p u a.advice c).state a.data.host.calls) := by
  have hit := (localStep (cur := Raw.machine) (p := p) (f := f)
    (snapshot l) c.live.stack o l.host.tape).1
  change _ = strip (effectAt Raw.machine (engine obs o) p f l c.live.stack) at hit
  rw [ran,strip] at hit
  obtain ⟨_,_,decl,bodyless⟩ := facts ok
  exact HostReserve.VC.Depth.control decl bodyless sync hit 1

theorem timing (depth : b.depth = u.depth+1) (enough : spent Raw.machine u c = false)
    {adv : Raw.Advice} (ran : (Raw.step Raw.machine p b adv c).status = .running) :
    Raw.step Raw.machine p {u with depth := u.depth+1} adv c =
      Raw.step Raw.machine p b adv c := by
  let v := {u with depth := u.depth+1}
  have time : spent Raw.machine v c = false := enough
  rcases Nat.le_total v.steps b.steps with le|le
  · exact StepBudget.same le depth.symm time
  exact (StepBudget.same le depth (unspent (.inl ran))).symm

theorem projectStep (ok : checked p = true) (sync : Calls.Synced u c l.host.calls)
    (depth : b.depth = u.depth+1) (enough : spent Raw.machine u c = false)
    (step : Go Raw.machine (engine obs o) p f b c (raised l) a)
    (pos : room a.data ≠ 0) :
    effectAt Raw.machine (engine obs o) p f l c.live.stack = .ok (reduceChange a) ∧
    Raw.step Raw.machine p u a.advice c = Raw.step Raw.machine p b a.advice c ∧
    Calls.Synced u (Raw.step Raw.machine p b a.advice c).state (lower a.data).host.calls := by
  obtain ⟨hit,shape,running,none⟩ := step
  have ran : effectAt Raw.machine (engine obs o) p f l c.live.stack =
      .ok (reduceChange a) := by
    rw [effect (facts ok).2.1,hit]
    simp [mixed,project,pos]
  obtain ⟨same,next⟩ := control ok sync ran
  have eq : Raw.step Raw.machine p u a.advice c = Raw.step Raw.machine p b a.advice c :=
    same.symm.trans (timing depth enough running)
  refine ⟨ran,eq,?_⟩
  rw [← eq]
  exact next shape (eq.symm ▸ running) none

#print axioms control
#print axioms timing
#print axioms projectStep
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
