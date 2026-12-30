import HostTypedMainStores

/-! With no incoming arguments every returned or retained owner is
    accounted for by an issued grant. At a handoff retain the initialized
    inventory through the last ordinary store and use the task contract
    for progress and fault exclusion beyond that boundary. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}

def CompletedMain (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (f : Func) (out : Dispatch.Rules.AnswerOf obs) : Prop :=
  HostReserve.enter p a = .success out ∧ HostReserve.entry bs a = .success out ∧
  Dispatch.Rules.Restored p f a out ∧ Predicted p a out ∧
  ∃ c t issued, Boot p a f c t ∧ (HostBox.start a f t).stock = issued ++ out.memory.stock ∧
    BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm issued

def Classified (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (a : HostBox.Request obs) (f : Func) (d : Driver obs) : Prop :=
  match Dispatch.read bs a with
  | .ordinary (.success out) => CompletedMain bs p a f out
  | .ordinary (.rejected why site ticks) =>
    why = .limit ∧ Prefix.AtLimit p a site ticks ∧ Limited bs p a
  | .handoff r =>
    a.fid ∈ ids ∧ Entry.enter p a = some r ∧
    HostReserve.enter p a = .rejected .invalid
      (Raw.Full.place Raw.machine r.ctrl.live.stack) (r.ctrl.ticks+1) ∧
    ∃ c t, Opening p a r f c t ∧ Inventory a f t r.data ∧ 0 < r.data.stock.length ∧
      (∀ n z u, Entry.Reach p f a d (origin a f c t) (.core n z u) →
        Inventory a f t u ∧ 0 < u.stock.length ∧
        Entry.Reach p f a d (.core n z u) (.jobs (Tasks.initial a.fid r))) ∧
      (∀ x, Entry.Reach p f a d (origin a f c t) x →
        x ≠ .refused ∧ (∀ why, x ≠ .jobs (.fault why)) ∧
        ((∀ y, ¬ Entry.Step p f a d x y) ↔ ∃ v, x = .jobs (.exit v))) ∧
      ∀ state, Tasks.Reachable (Constructor.machine p a.budget a.oracle d)
        (Tasks.initial a.fid r) state → ∀ why, state ≠ .fault why

theorem classified [Meaning] (empty : a.args = [])
    (safety : Safe bs p ids a f d) : Classified bs p ids a f d := by
  unfold Classified
  unfold Safe at safety
  cases dispatch : Dispatch.read bs a with
  | ordinary answer =>
    cases answer with
    | success out =>
      rw [dispatch] at safety
      obtain ⟨run,entry,restored,_,predicted⟩ := safety
      refine ⟨run,entry,restored,predicted,?_⟩
      obtain ⟨c,t,boot,_,_,unique,issued,stock,grant,perm⟩ := restored
      refine ⟨c,t,issued,boot,stock,grant,unique,?_⟩
      simpa only [empty,Calls.seen,List.zipIdx_nil,List.flatMap_nil,List.nil_append] using perm
    | rejected why site ticks =>
      rw [dispatch] at safety
      exact safety
  | handoff r =>
    rw [dispatch] at safety
    obtain ⟨member,start,halt,c,t,opening,inv,stock,post⟩ := safety
    refine ⟨member,start,halt,c,t,opening,inv,stock,?_,?_,?_⟩
    · intro n z u path
      obtain ⟨valid,pos,_,go⟩ := opening.preserves path
      exact ⟨valid,pos,go⟩
    · intro x path
      obtain ⟨live,ok,iff',_⟩ := post x path
      exact ⟨live,ok,iff'⟩
    · intro state path why eq
      exact (post _ (opening.exactTasks.mpr path)).2.1 why (congrArg Phase.jobs eq)

theorem completedMain [Meaning] (safety : Classified bs p ids a f d)
    (done : Returned bs p a f) :
    ∃ out, Dispatch.read bs a = .ordinary (.success out) ∧ CompletedMain bs p a f out := by
  obtain ⟨out,ok,_⟩ := done
  unfold Classified at safety
  cases dispatch : Dispatch.read bs a with
  | ordinary answer =>
    cases answer with
    | success last =>
      rw [dispatch] at safety
      exact ⟨last,rfl,safety⟩
    | rejected why site ticks =>
      rw [dispatch] at safety
      obtain ⟨_,_,⟨_,_,_,no,_⟩,_⟩ := safety
      cases ok.symm.trans no
  | handoff r =>
    rw [dispatch] at safety
    cases ok.symm.trans safety.2.2.1

#print axioms classified
#print axioms completedMain
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
