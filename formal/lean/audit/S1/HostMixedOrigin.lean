import HostMixedOffset

/-! An accepted setup consumes precisely two allocation answers
    between handoff and its parent table. The initial cursor is
    therefore the supplied cursor without a zero-start assumption. -/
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


theorem unchanged {kind : Tasks.Kind} (go : unwrap p b q kind = some (u,none)) :
    u.data = q.data := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def] at go
  obtain ⟨_,_,_,_,_,go⟩ := go
  split at go
  case isFalse => cases kind <;> simp [Option.bind_eq_some_iff] at go
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at go
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := go
  rfl

theorem consumed {i : Nat} {kind : Tasks.Kind} {c : Tasks.Cell Raw.Full.Value}
    (go : Clock.install p a q i kind = some (c,u)) :
    u.data.next = q.data.next+1 := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
  obtain ⟨d,_,x,_,_,_,go⟩ := go
  split at go <;> try contradiction
  rename_i v run
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at go
  obtain ⟨_,_,_,rfl⟩ := go
  rw [unchanged run]
  rfl

theorem initial (ready : Clock.Ready bs p a s) :
    s.initial.data.next = a.next := by
  have one := consumed ready.first
  have two := consumed ready.second
  have final := ready.parent.2
  omega

theorem starts (k : Nat) (q : Mutex.Start) :
    Tasks.Transport.pool (add k) (Clock.pool q) = Clock.pool (add k q) := by
  simp only [Tasks.Transport.pool,Clock.pool,Tasks.Transport.extendJobs]
  rfl

#print axioms unchanged
#print axioms consumed
#print axioms initial
#print axioms starts
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
