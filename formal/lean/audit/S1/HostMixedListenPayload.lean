import HostMixedListenStats

/-! Restore the constructor result to main at local seven. Both the
    write and the subsequent move occur in the ordinary store with
    the runtime retirement list preserved. -/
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

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

def payload (r : Sample obs) (x : Second obs) (addr : Int) (y : Trial obs) :=
  let s := EchoReceive.put (tested r x addr) 7 y.out.value
  {s with retired := y.out.memory.calls.live.store.retired ++ s.retired}

def restoredState (r : Sample obs) (x : Second obs) (addr : Int) (y : Trial obs) :
    Calls.State :=
  ⟨⟨10,payload r x addr y,[],[],none⟩,y.out.memory.calls.input,[],y.out.memory.calls.room+1⟩

def reached (req : HostBox.Request obs) (r : Sample obs) (x : Second obs)
    (addr : Int) (y : Trial obs) :=
  parent req r (Machine.Nest.resume y.out (restoredState r x addr y))

theorem delivery (h : Context p req r x q addr cap) (ok : statsChecks p = true)
    (made : Filled p r x y) :
    Machine.Nest.delivery p (waiting r x addr) y.out (restoredState r x addr y) := by
  obtain ⟨tags,finish⟩ := ReturnSlots.slotsPreserved made.ran
  change ReturnSlots.slots y.out.memory.calls =
    some (15,Calls.viewsOf y.child,Calls.loansOf y.child) at tags
  have alone : y.out.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [ReturnSlots.slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq,Calls.loansOf,Calls.mutsOf,made.params] at tags
  have fn : p.fns[y.out.memory.calls.live.fid]? = some y.child := by rw [tags.1,made.fn]
  have back : y.out.memory.calls.live.back = [] := tags.2.2
  simp only [Calls.finish,fn,Bool.and_eq_true,back,List.map_nil,List.append_nil] at finish
  have written : Calls.resume (waiting r x addr).caller (some 7) [] y.out.value =
      some (EchoReceive.put (tested r x addr) 7 y.out.value) :=
    h.clean.2.2.set (by decide) finish.1.2
  constructor
  · simp only [Calls.answer,Calls.Nest.join,Calls.Nest.bindAct,Calls.Nest.extend,alone,
      List.isEmpty_nil,ite_true,fn,back,Calls.collect,bindOk,mustOk,reqOk,pureOk,
      Prod.exists,Bool.and_eq_true]
    exact ⟨y.child,rfl,[],y.out.memory.calls.live.store,rfl,(),
      ⟨⟨finish.1.1.2,finish.1.2⟩,finish.2.1⟩,_,written,rfl⟩
  · have localType := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.fields).1).2
    have fit : Raw.Full.fits p true 64 (.Refined 2) y.out.value = true := by
      rw [made.value]
      exact (Bool.and_eq_true_iff.mp ok).2
    simp only [Calls.shape,Calls.State.acts,restoredState,List.all_cons,h.first.shape.caller]
    exact Bool.and_eq_true_iff.mpr ⟨assigned h.typed.2.2 localType fit,rfl⟩

theorem emptyDestination (h : Context p req r x q addr cap) (y : Trial obs) :
    (payload r x addr y).locals[8]? = some empty := by
  have width : 30 < r.parent.locals.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (layout h.first
      (Bool.and_eq_true_iff.mp h.ready).1).2.1).1
  simp [payload,tested,stored,got,pair,result,port,before,Reader.receive,Reader.put,
    EchoReceive.put,prepared h.first.shape.ready,fresh,show 8 < r.parent.locals.length by omega]

theorem moved (h : Context p req r x q addr cap) (made : Filled p r x y) :
    readOperand (payload r x addr y) (.Move 7) =
      some (EchoLock.stats 0 0,EchoReceive.put (payload r x addr y) 7 empty) ∧
    typed p r.parent (EchoReceive.put (payload r x addr y) 7 empty) = true := by
  have slot : (payload r x addr y).locals[7]? = some y.out.value :=
    h.clean.2.2.atSlot (by decide) _
  have inside : 7 < (payload r x addr y).locals.length :=
    (List.getElem?_eq_some_iff.mp slot).choose
  have live : y.out.value.live = true := by
    rw [made.value]
    simp [EchoLock.stats,Raw.Full.Value.live,Raw.Full.Value.every,filled]
  constructor
  · simp only [readOperand,load,locate,resolve,slot]
    simp [Raw.Full.get,guard,live,Store.replace,inside,EchoReceive.put,← made.value]
  · have localType := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.fields).1).2
    have checked := assigned (v := empty) h.typed.2.2 localType rfl
    simpa only [typed,EchoReceive.put,payload,List.set_set] using checked

#print axioms delivery
#print axioms emptyDestination
#print axioms moved
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
