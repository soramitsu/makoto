import HostMixedShutdownSenderTrail
import HostMixedShutdownGuardsRestore
import HostMixedShutdownGuardsEffect

/-! The service's budget and the sender's local guard samples
    refer to the same event stream. A taken loop needs a new
    sample, while an early return needs none. -/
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

def Credit (p : Schema.Program) (b : Raw.Budget) (c : Config) (view : Watch) :=
  ∃ t, Bound view t ∧ Raw.EchoBudget.Paid p b t (erase machine c)

inductive Logged (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) : Config → Mem → Watch → Prop
  | begin : Logged p g b initial before first initial before first
  | extend {c d : Config} {m u : Mem} {s r : Watch} {a : Raw.Advice}
      (past : Logged p g b initial before first c m s)
      (actor : c.live.fid = 5)
      (hit : effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
      (go : (Raw.step machine p b a c).status = .running)
      (same : (Raw.step machine p b a c).state = d)
      (seen : s.check p (erase machine c) m.calls.live.store a = some r) :
      Logged p g b initial before first d u r

def Samples (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) : Prop :=
  ∀ {c m view}, Logged p g b initial before first c m view →
    c.live.fid = 5 → ∀ {u a}, effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩ →
      ∃ r, view.check p (erase machine c) m.calls.live.store a = some r

theorem Credit.advance (funded : Credit p b c view)
    (hit : effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step machine p b a c).status = .running)
    (same : (Raw.step machine p b a c).state = d)
    (seen : view.check p (erase machine c) m.calls.live.store a = some next) :
    Credit p b d next := by
  obtain ⟨_,bound,paid⟩ := funded
  obtain ⟨fits,after⟩ := sampled bound hit seen
  have rest := (Raw.EchoBudget.advance paid fits).2 (by simp [go,Raw.continuing])
  rw [same] at rest
  exact ⟨_,after,rest⟩

theorem Samples.remaining (obs : Samples p g b initial before first)
    (path : Trail p g b c m e v)
    (past : Logged p g b initial before first c m view)
    (ready : Credit p b c view) :
    ∃ r, Logged p g b initial before first e v r ∧ Credit p b e r := by
  induction path generalizing view with
  | here => exact ⟨_,past,ready⟩
  | next _ actor _ hit go same _ ih =>
    obtain ⟨r,seen⟩ := obs past actor hit
    exact ih (.extend past actor hit go same seen) (ready.advance hit go same seen)

theorem Samples.room (obs : Samples p g b initial before first)
    (ready : Credit p b initial first) : Room p g b initial before := by
  intro d u path _
  obtain ⟨_,_,_,_,paid⟩ := obs.remaining path .begin ready
  exact Raw.EchoBudget.notSpent paid

#print axioms Credit.advance
#print axioms Samples.remaining
#print axioms Samples.room
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
