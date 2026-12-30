import HostWorkerSharedPrefix

/-! Tie both live worker paths to the same independently decoded
    program. The source node supplies the host context for dispatch.
    No parent startup or network trace is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform install origin runs matchesAdvice Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192


variable {bs : List UInt8} {p : Schema.Program}

def inspect (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard ((Launch.inspect p).isSome && EchoHandoff.verify p && EchoClose.accepts p)
  return p

theorem inspected (ok : inspect bs = some p) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g frame sender body sp sites inner loc counter, Launch.inspect p = some (f,decl) ∧
      EchoHandoff.Bridge p g frame sender body sp sites inner ∧
      EchoClose.Bundle p g loc body.code counter ∧ EchoClose.accepts p = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Calls.guarded,Bool.and_eq_true,Option.isSome_iff_exists,Prod.exists] at ok
  obtain ⟨p,read,_,⟨⟨⟨f,decl,entry⟩,handoff⟩,closed⟩,rfl⟩ := ok
  have verify : EchoClose.verify bs = true := (Option.any_eq_true ..).mpr ⟨p,read,closed⟩
  rw [EchoLock.decodeExact] at read
  obtain ⟨q,h,loc,code,counter,dec,_,bundle⟩ := EchoClose.checked verify
  cases Option.some.inj (dec.symm.trans read)
  obtain ⟨g,frame,sender,body,sp,sites,inner,point⟩ := EchoHandoff.verified handoff
  cases Option.some.inj (bundle.worker.symm.trans point.worker.receive.worker)
  cases Option.some.inj (bundle.body.symm.trans point.worker.body)
  exact ⟨Raw.uniqueAt read,_,_,_,_,_,_,_,_,_,_,_,entry,point,bundle,closed⟩

theorem fromBytes [Meaning] (ok : inspect bs = some p) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body, ∀ b : Raw.Budget, 22 ≤ b.steps → 1 < b.depth →
      ∀ (z : Start) (x y : Int), 0 < x → Raw.Data.inRange .I64 x = true → (y = 0 ∨ y = 1) →
        ∃ q w, Prefix p f g decl body b x y z q w := by
  obtain ⟨unique,f,decl,g,_,_,body,_,_,_,_,_,entry,point,closed,accepted⟩ := inspected ok
  exact ⟨unique,f,decl,g,body,fun _ room depth z _ _ pos signed waiter =>
    first entry point closed accepted pos signed waiter z room depth⟩

/-- A concrete host context for the worker. Dispatch supplies the
    child scalars, shared arguments and fresh control state. -/
def seed (f : Func) (tape : HostLive.Machine.Tape emptyObs) : Start :=
  ⟨⟨Raw.start Raw.machine 10 (f.body.getD []),[],0⟩,
    ⟨⟨Calls.boot f 10 ⟨[],[],[]⟩ ⟨22,2⟩,Effects.World.finite [],tape⟩,2,[]⟩,fun _ => none⟩

theorem inhabited [Meaning] (ok : inspect bs = some p) :
    ∃ f decl g body q w, Prefix p f g decl body ⟨22,2⟩ 1 1
      (seed f (fun _ site => Host.fallback emptyObs site.call site.initial)) q w := by
  obtain ⟨_,f,decl,g,body,all⟩ := fromBytes ok
  exact ⟨f,decl,g,body,all ⟨22,2⟩ (by decide) (by decide) _ 1 1 (by decide)
    (by decide) (Or.inr rfl)⟩

#print axioms inspected
#print axioms fromBytes
#print axioms inhabited
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
