import HostCellRelayAdmission

/-! Inspect the actual package and protect the shared closure in both
    orders of the granted spawn. This task rule uses the checked root
    budget, the two successful initial allocations and the delivered
    captures. The worker tape and all later task choices are arbitrary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {launch z child w : Start}
    {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {m : Mutex.Machine} {a : Table} {bs : List UInt8} {o : Heap.Oracle}

theorem remaining {n k : Nat} {out : Choices.State} (h : Choices.Forced m a k out)
    (bound : Race.Ends m n (.running a)) : Race.Ends m (n-k) out := by
  induction h with
  | start => exact bound
  | step _ unique ih =>
    rw [← Nat.sub_sub]
    exact (Race.shorter ih ((unique _).mpr rfl)).2

theorem orders [Meaning] (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p z child w decl body sp)
    (one : o 0 = true) (two : o 1 = true) (tape : Race.Tape)
    (name : Nat → Nat) (different : name 1 ≠ name 2) :
    let sys := Race.system p tape o
    let r := resultPool (incoming s o launch) z child true
    let u := r.resume 1 10 (Choices.held z true accept)
    EntryAt p sys name s.firstPool 5 r child w ∧ EntryAt p sys name s.firstPool 4 u child w := by
  intro sys r u
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  have h := Mutex.Accept.scheduled input fn one two
  obtain ⟨_,mu,counter,_⟩ := Mutex.contents s o (Mutex.joined h.approach.joined)
  let act := Race.service p (Prefix.action p) tape
  have before := Choices.prelude input o act
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨one,two⟩)] at before
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := Choices.exhaustive input fn one two refused granted act
  have fork : Tasks.Step sys (.running (incoming s o launch)) (.running r) :=
    (Choices.forkStep rows.start).mpr (.inr rfl)
  have first : Tasks.Step sys (.running r) (.running u) :=
    (Choices.firstSteps rows.granted).mpr (.inl rfl)
  have path := Tasks.Reachable.step before.reached fork
  have bound := remaining before (Race.grants inspected ok checked tape o one two)
  have left := (Race.shorter bound fork).2
  have right := (Race.shorter left first).2
  have post := (Post.fromSpawn h true granted).1
  let x := Mutex.Accept.back z (some 2)
  let y := Choices.held z true accept
  have move : (Choices.legacy p o).dispatch x = .next y := post.dispatch h.callerId h.memory
  have next : sys.dispatch x = .next y := by
    simp [sys,Choices.machine,move,Choices.route]
  have stop : sys.dispatch y = .fault .limit := Choices.cutoff (z := z) post.path
  have pair : Choices.Pair r x child := Choices.incomingOnly.fork rfl z child
  have parent : ParentAt sys name r := .convert pair.parent (Owners.replyRefs h name true)
    (Owners.pauseRefs name _ _ _) next stop
  have job := admitted.job inspected ok checked h.childCursor o tape
  have worker : WorkerAt p sys r := .active pair.worker job mu counter
  have current : Station p sys name r :=
    ⟨(show 2 < 3 by decide),parent,worker,pair.vacant,(Owners.selectedOwners h name different true).2.2.2⟩
  have action := admitted.action h.childCursor o tape
  refine ⟨entryAt different path current left pair.worker action,?_⟩
  rcases current.moves first with bad|⟨_,eq,after,_⟩
  · contradiction
  cases eq
  exact entryAt different (.step path first) after right pair.worker action

def inspect (bs : List UInt8) : Option (Schema.Program × Mutex.Chain) := do
  let (p,s) ← Decision.inspect bs
  guard (Prefix.verified p)
  return (p,s)

theorem fromBytes (checked : inspect bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∃ launch z child w decl body sp accept, Admitted p z child w decl body sp ∧
      ∀ o : Heap.Oracle, o 0 = true → o 1 = true →
      ∀ (tape : Race.Tape) (name : Nat → Nat), name 1 ≠ name 2 →
      let sys := Race.system p tape o
      let r := resultPool (incoming s o launch) z child true
      let u := r.resume 1 10 (Choices.held z true accept)
      EntryAt p sys name s.firstPool 5 r child w ∧ EntryAt p sys name s.firstPool 4 u child w := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at checked
  obtain ⟨_,_,inspected,_,ok,rfl,rfl⟩ := checked
  obtain ⟨same,launch,z,child,decl,_,accept,valid,_⟩ := Decision.inspectSound inspected
  obtain ⟨w,body,sp,admitted⟩ := admit valid
  exact ⟨same,launch,z,child,w,decl,body,sp,accept,admitted,fun _ one two =>
    orders inspected ok valid admitted one two⟩

#print axioms remaining
#print axioms orders
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
