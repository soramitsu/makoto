import HostMixedReaderLimit

/-! Use ordinary VM effects for the caller's copies, suspension and
    restored U64. The second invocation sees the first reader's returned
    input state, with one frame available for the nested parser. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

variable {x : Second obs}

def copied (r : Sample obs) :=
  EchoParent.action (Reader.receive r.frame r.answer) (port r)
    r.answer.memory.world r.answer.memory.tape

def waiting (r : Sample obs) : Calls.Nest.Parent :=
  ⟨⟨10,port r,[],[],none⟩,[],some 2⟩

def receive (r : Sample obs) (x : Second obs) : Calls.State :=
  ⟨⟨10,result r x.answer,[],[],none⟩,x.answer.memory.calls.input,[],
    x.answer.memory.calls.room+1⟩

def configured (r : Sample obs) (x : Second obs) :=
  EchoParent.action (receive r x) (pair r x.answer) x.answer.memory.world x.answer.memory.tape

theorem firstCopy (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Machine.perform p (Machine.Nest.resume r.answer (Reader.receive r.frame r.answer)) copyPort =
        .ok {data := copied r} ∧ Calls.shape p (copied r).calls = true := by
  have localTypes := (layout h ok).2.1
  have caller : EchoParent.Caller p r.parent (Reader.receive r.frame r.answer) :=
    ⟨h.shape.caller,rfl,rfl⟩
  obtain ⟨clear,slot⟩ := clean h localTypes
  have live : r.answer.value.live = true := by
    obtain ⟨_,value,_⟩ := h.word
    rw [value]
    exact EchoReceive.numberLive ..
  refine ⟨EchoParent.useStep caller clear (by decide : 1 ≤ 30) slot live,?_⟩
  have type := (typedSlots h localTypes ran.word).1
  simp only [Calls.shape,Calls.State.acts,copied,EchoParent.action,Machine.put,
    Reader.receive,List.all_cons,h.shape.caller]
  exact Bool.and_eq_true_iff.mpr ⟨type,rfl⟩

theorem openCall (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Machine.perform p (copied r) invoke =
        .ok {data := Machine.Nest.lift (waiting r) (start r x)} ∧
    Calls.Nest.Valid p (waiting r) ∧
    Calls.shape p (Machine.Nest.lift (waiting r) (start r x)).calls = true := by
  have caller : EchoParent.Caller p r.parent (Reader.receive r.frame r.answer) :=
    ⟨h.shape.caller,rfl,rfl⟩
  have room : 0 < (Reader.receive r.frame r.answer).room := by
    rw [restored h]
    exact Nat.lt_of_lt_of_le (by decide) h.deep
  obtain ⟨_,localTypes,_,nullary⟩ := layout h ok
  have typedUp := (typedSlots h localTypes ran.word).1
  have valid : Calls.Nest.Valid p (waiting r) := by
    simp [Calls.Nest.Valid,waiting,h.shape.caller,typedUp]
  have typedReader := (Bool.and_eq_true_iff.mp ok).2
  simp only [ran.fn,Option.any_some] at typedReader
  have typed : Calls.shape p (start r x).calls = true := by
    simp [Calls.shape,Calls.State.acts,start,Calls.boot,ran.fn,typedReader]
  refine ⟨?_,valid,Calls.Nest.shaped _ valid typed⟩
  have run := EchoParent.openChild (s := port r) (w := r.answer.memory.world)
    (rs := r.answer.memory.tape) caller room nullary ran.fn 2
  simp only [EchoParent.nullary,ran.fn,Option.any_some,Bool.and_eq_true,
    List.isEmpty_iff] at nullary
  simp only [EchoParent.child,restored h] at run
  simp only [Machine.Nest.lift,start,Calls.Nest.join,Calls.boot,Calls.viewsOf,Calls.loansOf,
    Calls.mutsOf,nullary.2,budget]
  exact run

theorem delivered (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Machine.Nest.delivery p (waiting r) x.answer (receive r x) := by
  obtain ⟨_,localTypes,_,nullary⟩ := layout h ok
  simp only [EchoParent.nullary,ran.fn,Option.any_some,Bool.and_eq_true,
    List.isEmpty_iff] at nullary
  obtain ⟨tags,finish⟩ := ReturnSlots.slotsPreserved ran.run
  change ReturnSlots.slots x.answer.memory.calls =
    some (9,Calls.viewsOf x.reader,Calls.loansOf x.reader) at tags
  have alone : x.answer.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [ReturnSlots.slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq,Calls.loansOf,Calls.mutsOf,nullary.2] at tags
  have fn : p.fns[x.answer.memory.calls.live.fid]? = some x.reader := by rw [tags.1,ran.fn]
  have back : x.answer.memory.calls.live.back = [] := tags.2.2
  simp only [Calls.finish,fn,Bool.and_eq_true,back,List.map_nil,List.append_nil] at finish
  have written : Calls.resume (waiting r).caller (some 2) [] x.answer.value =
      some (EchoReceive.put (port r) 2 x.answer.value) :=
    (readyPort h localTypes).set (by decide) finish.1.2
  constructor
  · simp only [Calls.answer,Calls.Nest.join,Calls.Nest.bindAct,Calls.Nest.extend,alone,
      List.isEmpty_nil,ite_true,fn,back,Calls.collect,bindOk,mustOk,reqOk,pureOk,
      Prod.exists,Bool.and_eq_true]
    exact ⟨x.reader,rfl,[],x.answer.memory.calls.live.store,rfl,(),
      ⟨⟨finish.1.1.2,finish.1.2⟩,finish.2.1⟩,_,written,rfl⟩
  · simp only [Calls.shape,Calls.State.acts,receive,List.all_cons,h.shape.caller]
    exact Bool.and_eq_true_iff.mpr ⟨(typedSlots h localTypes ran.word).2.1,rfl⟩

theorem lastCopy (h : Ran p req r) (ok : checks p = true) (ran : Parsed p r x) :
    Machine.perform p (Machine.Nest.resume x.answer (receive r x)) copyLimit =
        .ok {data := configured r x} ∧ Calls.shape p (configured r x).calls = true := by
  have localTypes := (layout h ok).2.1
  have caller : EchoParent.Caller p r.parent (receive r x) := ⟨h.shape.caller,rfl,rfl⟩
  obtain ⟨clear,slot⟩ := readyLimit h localTypes ran.word
  have live : x.answer.value.live = true := by
    obtain ⟨_,value,_⟩ := ran.word
    rw [value]
    exact EchoReceive.numberLive ..
  refine ⟨EchoParent.useStep caller clear (by decide : 3 ≤ 30) slot live,?_⟩
  simp only [Calls.shape,Calls.State.acts,configured,EchoParent.action,Machine.put,
    receive,List.all_cons,h.shape.caller]
  exact Bool.and_eq_true_iff.mpr ⟨(typedSlots h localTypes ran.word).2.2,rfl⟩

#print axioms firstCopy
#print axioms openCall
#print axioms delivered
#print axioms lastCopy
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
