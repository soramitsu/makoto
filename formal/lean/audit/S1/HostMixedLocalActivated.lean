import HostMixedLocalBranches

/-! Check the converted parent and activated worker. The proof
    inserts the two real entry configurations into an invariant,
    independently of which task is selected first. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {s : Clock.Setup} {worker : Raw.Budget} {d : Clock.Delivery} {minimum slice : Nat}
    {m : Mutex.Machine} {spec : Contract} {tag : Nat}

/-- Extension affects only the frame predicate. Cell and return
    predicates also occur as hypotheses in action rules. -/
def extend (d : Clock.Delivery) (spec : Contract) : Contract :=
  {spec with frame := fun i q => spec.frame i q ∨
    (i = 10 ∧ q = d.reply) ∨ (i = 14 ∧ q = d.child)}

theorem extended {act : Mutex.Act} (ok : act.goals m spec tag) :
    act.goals m (extend d spec) tag := by
  cases act with
  | next => exact .inl ok
  | host => exact fun x yes => .inl (ok x yes)
  | ret | fault => exact ok
  | spawn => exact ⟨.inl ok.1,.inl ok.2.1,fun j => .inl (ok.2.2 j)⟩
  | join | intoInner => exact fun x yes => .inl (ok x yes)
  | newCell => exact ⟨ok.1,fun j => .inl (ok.2 j)⟩
  | withLock =>
    exact ⟨ok.pre,ok.progress,ok.callee,fun v cell req y x next post =>
      .inl (ok.post v cell req y x next post)⟩
  | atomic j t op =>
    cases op with
    | load => exact fun x cell => .inl (ok x cell)
    | store => exact ⟨ok.1,.inl ok.2⟩
    | swap => exact ⟨ok.1,fun x cell => .inl (ok.2 x cell)⟩
    | compareExchange | fetchAddWrap =>
      exact ⟨ok.1,ok.2.1,fun x cell => .inl (ok.2.2 x cell)⟩

structure ActivePair (m : Mutex.Machine) (s : Clock.Setup) (d : Clock.Delivery)
    (spec : Contract) : Prop where
  parent : spec.frame 10 d.parent
  worker : spec.frame 14 d.service
  mutex : spec.cell 2 s.mu
  atomic : spec.cell 3 s.count
  rules : Tasks.AllGoals m spec
  closed : ∀ tag q, spec.frame tag q → ∀ w, ¬ Source q w

theorem activated (parent : m.dispatch d.reply = .next d.parent)
    (worker : m.dispatch d.child = .next d.service)
    (admitted : Branch m s d true spec) : ActivePair m s d spec := by
  have left := admitted.rules 10 d.reply admitted.parent
  have right := admitted.rules 14 d.child (admitted.child rfl)
  rw [parent] at left
  rw [worker] at right
  exact ⟨left,right,admitted.mutex,admitted.atomic,admitted.rules,admitted.closed⟩

theorem inserted (parent : m.dispatch d.reply = .next d.parent)
    (worker : m.dispatch d.child = .next d.service)
    (left : ∀ w, ¬ Source d.reply w) (right : ∀ w, ¬ Source d.child w)
    (ok : ActivePair m s d spec) : Branch m s d true (extend d spec) := by
  refine ⟨.inr (.inl ⟨rfl,rfl⟩),fun _ => .inr (.inr ⟨rfl,rfl⟩),
    ok.mutex,ok.atomic,?_,?_⟩
  · intro i q frame
    rcases frame with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact extended (ok.rules _ _ old)
    · rw [parent]; exact .inl ok.parent
    · rw [worker]; exact .inl ok.worker
  · intro i q frame
    rcases frame with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ok.closed i q old
    · exact left
    · exact right

theorem pairIff (ok : Clock.Prepared bs p a s worker d) (size : 2 ≤ slice)
    (fixed : d.issued.aux = Mutex.Accept.fixed) :
    let m := Clock.renew p a minimum slice worker
    (∃ law, Branch m s d true law) ↔ (∃ law, ActivePair m s d law) := by
  have parent := ok.newReply size minimum
  have child : (Clock.renew p a minimum slice worker).dispatch d.child = .next d.service :=
    (ok.workerStep (Clock.allowedUntil minimum slice d.child)).1
  constructor
  · rintro ⟨law,h⟩
    exact ⟨law,activated parent child h⟩
  rintro ⟨law,h⟩
  refine ⟨extend d law,inserted parent child ?_ ?_ h⟩
  · rintro w ⟨_,_,⟨_,_,_,_,raw⟩|⟨_,_,_,raw⟩⟩ <;>
      simp only [Clock.Delivery.reply,Mutex.Accept.back,fixed] at raw <;> contradiction
  · rintro w ⟨same,_⟩
    rw [ok.first.1] at same
    contradiction

#print axioms extended
#print axioms activated
#print axioms inserted
#print axioms pairIff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
