import HostCellFiniteResults

/-! The zero branch arrives at the no-deadline park with 128 ticks
    spent. A separate larger budget lets the instruction switch. Its
    return value goes to the original destination before site 73. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

def declaration (p : Schema.Program) : Bool :=
  (p.fns[10]?).any (fun f => EchoShared.localTypes f [(48,.Int .I64)]) &&
  (p.fns[37]?).any fun g => g.body.isNone && (match g.intrinsic,g.params with
    | some (.Sync .TaskPark),[⟨0,.Value⟩] => true
    | _,_ => false) && ThreadQuestions.signature g (.Sync .TaskPark)

def resume (p : Schema.Program) (b : Raw.Budget) (u : Start) : Start :=
  Mutex.movedTo u (Raw.step Raw.machine p b {switches := true} u.ctrl).state
    (EchoCounter.put (store u) 48 (number 0 .I64))

def park (p : Schema.Program) (b : Raw.Budget) (u : Start) : Option WorkerTurn.Config := do
  guard (declaration p && hole u 48)
  let .block w :: _ := u.ctrl.live.stack | none
  let some (⟨.Call (some 48) (.Fn 37)
    [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,_⟩,_) := Raw.machine.fetch w | none
  let e := Raw.step Raw.machine p b {switches := true} u.ctrl
  let .switched := e.status | none
  return e.state

def install (u : Start) (c : WorkerTurn.Config) (status : Raw.Full.Value) : Option Start := do
  let m ← Raw.Full.assign (store u) ⟨48,[]⟩ status
  return Mutex.movedTo u c m

variable {p : Schema.Program} {b : Raw.Budget} {f : Func} {g a u : Start}

theorem switched (cut : Detach.Cutoff p f g 0 a u) (tag : declaration p = true)
    (free : hole u 48 = true) (room : 129 ≤ b.steps) :
    let e := Raw.step Raw.machine p b {switches := true} u.ctrl
    e.status = .switched ∧ e.state.ticks = 129 ∧ park p b u = some e.state := by
  intro e
  obtain ⟨w,rest,sp,next,stack,fetch⟩ := cut.code
  change Raw.machine.fetch w = some (⟨.Call (some 48) (.Fn 37)
    [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,sp⟩,next) at fetch
  obtain ⟨fn,idx,ok⟩ := (Option.any_eq_true ..).mp ((Bool.and_eq_true _ _).mp tag).2
  have body := Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ok).1).1
  have move : e.status = .switched ∧ e.state.ticks = 129 := by
    simp [e,Raw.step,Raw.dispatch,stack,fetch,Raw.fetch,Raw.locking,cut.stopped.1,
      Nat.not_lt_of_ge room,Raw.plan,Raw.invoke,idx,body,Raw.act]
  refine ⟨move.1,move.2,?_⟩
  have go : (Raw.step Raw.machine p b {switches := true} u.ctrl).status = .switched := move.1
  simp [park,tag,free,stack,fetch,go,guard,e]

theorem installed (free : hole u 48 = true) (p : Schema.Program) (b : Raw.Budget) :
    let v := resume p b u
    install u (Raw.step Raw.machine p b {switches := true} u.ctrl).state (number 0 .I64) = some v ∧
    (store v).locals[48]? = some (number 0 .I64) ∧
    (∀ i, i ≠ 48 → (store v).locals[i]? = (store u).locals[i]?) ∧
    v.aux = u.aux ∧ v.data.host.world = u.data.host.world ∧ v.data.host.tape = u.data.host.tape ∧
    v.data.next = u.data.next ∧ v.data.stock = u.data.stock := by
  have writable : EchoCounter.writable (store u) 48 :=
    ⟨_,beq_iff_eq.mp (Bool.and_eq_true_iff.mp free).1,by
      simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  obtain ⟨assigned,read,other⟩ := EchoCounter.installed writable (EchoReceive.numberLive 0 .I64)
  refine ⟨?_,read,other,rfl,rfl,rfl,rfl,rfl⟩
  simp [install,assigned,resume]

#print axioms switched
#print axioms installed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park
