import HostMixedShutdownWritebackStep

/-! Keep the guard history for function 6 distinct from function 5.
    The held worker is restored at each return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}

inductive Slide.Logged (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) : Config → Mem → Watch → Prop
  | begin : Slide.Logged p g b initial before first initial before first
  | extend {c d : Config} {m u : Mem} {s r : Watch} {a : Raw.Advice}
      (past : Slide.Logged p g b initial before first c m s)
      (actor : c.live.fid = 6)
      (hit : effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
      (go : (Raw.step machine p b a c).status = .running)
      (same : (Raw.step machine p b a c).state = d)
      (seen : s.check p (erase machine c) m.calls.live.store a = some r) :
      Slide.Logged p g b initial before first d u r

def Slide.Samples (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) : Prop :=
  ∀ {c m view}, Slide.Logged p g b initial before first c m view →
    c.live.fid = 6 → ∀ {u a}, effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩ →
      ∃ r, view.check p (erase machine c) m.calls.live.store a = some r

theorem Slide.Logged.caller {origin : Caller}
    (past : Slide.Logged p g b initial before first c m view)
    (saved : origin.held (erase machine initial).saved first.callers)
    (different : origin.frame.fid ≠ 6) :
    origin.kept (erase machine c) view := by
  induction past with
  | begin => exact .inl saved
  | @extend c d m u s r a _ actor _ go same seen ih =>
    have prior := ih.resolve_right (fun pair => different (pair.1.symm.trans actor))
    have running : (Raw.step Raw.source p b a (erase machine c)).status = .running := by
      rw [← Raw.simulation machine]
      exact go
    have out := Caller.step prior running seen
    rw [← Raw.simulation machine,Raw.observe,same] at out
    exact out

#print axioms Slide.Logged.caller
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
