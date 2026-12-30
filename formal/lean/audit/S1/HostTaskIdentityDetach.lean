import HostTaskIdentityRelay

/-! Parent conversions move the task and the payload of its option.
    The ordinary task arguments and the lock slot stay separate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {worker b : Raw.Budget} {o : Heap.Oracle} {act : Mutex.Act}
    {id : Nat} {c : Mutex.Start} {bs : List UInt8}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

open Mutex.Accept
variable {f g : Makoto.S1.Frame} {v : Makoto.S1.Value} {pat : Switch.Pattern}
    {src dst site k : Nat} {h d : HostSpawn.Snapshot} {choice : Post.Task}

theorem slotInstall (ok : Switch.install (.move src) pat v f = some g)
    (free : some 1 ∉ Switch.targets pat) : g 1 = f 1 := by
  rw [Switch.install] at ok
  split at ok <;> try contradiction
  exact Switch.unbound ok free

theorem slotVariant {op : Makoto.S1.Operand}
    (ok : (execute ⟨10,site⟩ f (.bind dst (.variant 4 k [op]))).toOption = some g)
    (other : 1 ≠ dst) (safe : ∀ v w, Makoto.S1.operand f op = some (v,w) → w 1 = f 1) :
    g 1 = f 1 := by
  cases read : Makoto.S1.operand f op with
  | none =>
    simp only [execute,Makoto.S1.eval,Makoto.S1.need,operands,read] at ok
    contradiction
  | some pair =>
    obtain ⟨v,w⟩ := pair
    have same := safe v w read
    have eq : some (setSlot w dst (some (.variant 4 k [v]))) = some g := by
      rw [← ok]
      simp only [execute,Makoto.S1.eval,Makoto.S1.need,operands,read]
      rfl
    cases eq
    exact (if_neg other).trans same

theorem slotSuccess (ok : (execute ⟨10,56⟩ f (.bind 37 (.variant 4 0 [.move 36]))).toOption =
    some g) : g 1 = f 1 :=
  slotVariant ok (by decide) (fun _ _ ran => (move_consumes ran).2 1 (by decide))

theorem slotRecord (ok : (execute ⟨10,57⟩ f (.bind 38 (.record 3 []))).toOption = some g) :
    g 1 = f 1 := by
  change some (setSlot f 38 (some (.record 3 []))) = some g at ok
  cases ok
  rfl

theorem slotFailure (ok : (execute ⟨10,58⟩ f (.bind 37 (.variant 4 1 [.copy 38]))).toOption =
    some g) : g 1 = f 1 := by
  apply slotVariant ok (by decide)
  intro v w read
  simp only [Makoto.S1.operand,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,_,_,rfl⟩ := read
  rfl

theorem slotConsumed (ok : HostDetach.consume h 39 = some (id,d)) : d.slots 1 = h.slots 1 := by
  obtain ⟨⟨v,t⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  simp only at ok
  split at ok <;> try contradiction
  cases ok
  exact (move_consumes read).2 _ (by decide)

theorem slotFirst (ok : Post.firstFrame h = some d) : d.slots 1 = h.slots 1 := by
  simp only [Post.firstFrame,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def] at ok
  obtain ⟨v,u,read,act⟩ := ok
  have old := (move_consumes read).2 1 (by decide)
  split at act
  · obtain ⟨_,install,act⟩ := Option.bind_eq_some_iff.mp act
    obtain ⟨_,write,eq⟩ := Option.bind_eq_some_iff.mp act
    cases eq
    exact (slotSuccess write).trans ((slotInstall install (by decide)).trans old)
  obtain ⟨_,_,act⟩ := Option.bind_eq_some_iff.mp act
  obtain ⟨_,install,act⟩ := Option.bind_eq_some_iff.mp act
  obtain ⟨_,write,eq⟩ := Option.bind_eq_some_iff.mp act
  cases eq
  exact (slotRecord write).trans ((slotInstall install (by decide)).trans old)

theorem slotConvert (ok : EchoDetach.convert f = some g) : g 1 = f 1 := by
  simp only [EchoDetach.convert,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨v,u,read,act⟩ := ok
  have old := (move_consumes read).2 1 (by decide)
  split at act
  · obtain ⟨_,install,write⟩ := Option.bind_eq_some_iff.mp act
    exact (slotSuccess write).trans ((slotInstall install (by decide)).trans old)
  simp only [Option.bind_eq_some_iff] at act
  obtain ⟨_,_,_,install,_,write,last⟩ := act
  exact (slotFailure last).trans
    ((slotRecord write).trans ((slotInstall install (by decide)).trans old))

theorem slotSecond (ok : Post.secondFrame h = some (choice,d)) : d.slots 1 = h.slots 1 := by
  unfold Post.secondFrame at ok
  split at ok
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨s,convert,v,u,read,act⟩ := ok
    have middle : s 1 = h.slots 1 := by first | exact slotFailure convert | cases convert; rfl
    have old := ((move_consumes read).2 1 (by decide)).trans middle
    split at act
    · obtain ⟨_,install,act⟩ := Option.bind_eq_some_iff.mp act
      obtain ⟨⟨_,_⟩,drop,eq⟩ := Option.bind_eq_some_iff.mp act
      cases eq
      exact (slotConsumed drop).trans ((slotInstall install (by decide)).trans old)
    obtain ⟨_,_,act⟩ := Option.bind_eq_some_iff.mp act
    obtain ⟨_,install,eq⟩ := Option.bind_eq_some_iff.mp act
    cases eq
    exact (slotInstall install (by decide)).trans old

theorem slotDetach (ok : EchoDetach.run p h = some (choice,d)) : d.slots 1 = h.slots 1 := by
  unfold EchoDetach.run at ok
  split at ok <;> try contradiction
  simp only [EchoDetach.dispatch,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨s,convert,v,u,read,act⟩ := ok
  have old := ((move_consumes read).2 1 (by decide)).trans (slotConvert convert)
  split at act
  · obtain ⟨_,install,act⟩ := Option.bind_eq_some_iff.mp act
    obtain ⟨⟨_,_⟩,drop,eq⟩ := Option.bind_eq_some_iff.mp act
    cases eq
    exact (slotConsumed drop).trans ((slotInstall install (by decide)).trans old)
  obtain ⟨_,_,act⟩ := Option.bind_eq_some_iff.mp act
  obtain ⟨_,install,eq⟩ := Option.bind_eq_some_iff.mp act
  cases eq
  exact (slotInstall install (by decide)).trans old

#print axioms slotFirst
#print axioms slotSecond
#print axioms slotDetach

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
