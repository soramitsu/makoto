import HostMixedShutdownWorkerForwardSearch

/-! The local data writes preceding the resumed search preserve
    the lock request, handle table and atomic continuation exactly. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


variable {i k locks : Nat} {job : Continuous.Lock} {value : Continuous.Counter}

theorem Before.inspect (h : Before p g b n w q)
    (hit : Continuous.inspect p b i q = some job) :
    Continuous.inspect p b (i+n) w = some job := by
  cases ok : run p g b i q.ctrl q.data.host with
  | none =>
    simp only [Continuous.inspect,h.declared,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,ok] at hit
    obtain ⟨_,_,_,bad,_⟩ := hit
    contradiction
  | some u =>
    obtain ⟨c,m⟩ := u
    have earlier := h.path.steps _ _ _ ok
    simp only [Continuous.inspect,h.declared,Option.bind_eq_bind,Option.bind_some,
      Nat.add_comm i n,h.actor,earlier,ok,h.same] at hit ⊢
    exact hit

theorem Before.toCounter (h : Before p g b n w q)
    (hit : Continuous.counter p b i q = some value) :
    Continuous.counter p b (i+n) w = some value := by
  obtain ⟨_,held,_⟩ := located hit
  cases ok : run p g b i q.ctrl q.data.host with
  | none =>
    simp only [Continuous.counter,h.declared,held,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,ok] at hit
    obtain ⟨_,_,_,bad,_⟩ := hit
    contradiction
  | some u =>
    obtain ⟨c,m⟩ := u
    have earlier := h.path.steps _ _ _ ok
    simp only [Continuous.counter,h.declared,Option.bind_eq_bind,Option.bind_some,
      Nat.add_comm i n,h.actor,h.held,held,earlier,ok,h.same] at hit ⊢
    exact hit

theorem Before.longest (h : Before p g b n w q)
    (hit : Early.longest p b k q = some (value,locks)) :
    Early.longest p b k w = some (value,locks) := by
  rw [Early.longest] at hit ⊢
  cases seen : locate p b q with
  | none => simp [seen] at hit
  | some plan =>
    cases plan with
    | retire => simp [seen] at hit
    | add i =>
      cases ok : Continuous.counter p b i q with
      | none => simp [seen,ok] at hit
      | some job =>
        simp only [seen,ok,h.addAt seen,Option.bind_eq_bind,Option.bind_some,h.toCounter ok] at hit ⊢
        exact hit
    | lock i =>
      cases k with
      | zero => simp [seen] at hit
      | succ k =>
        cases ok : Continuous.inspect p b i q with
        | none => simp [seen,ok] at hit
        | some job =>
          simp only [seen,ok,h.lockAt seen,Option.bind_eq_bind,Option.bind_some,h.inspect ok] at hit ⊢
          exact hit

#print axioms Before.inspect
#print axioms Before.toCounter
#print axioms Before.longest
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
