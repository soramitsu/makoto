import HostMixedReaderNest

/-! Transfer the nullary port reader's U16 to main's actual first
    destination. The nested return restores the suspended caller and
    keeps its retired identities. -/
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

variable {t : Store} {input : Calls.Oracle} {w : Effects.World} {tape : Machine.Tape obs}
    {v : Raw.Full.Value}

def destination (f : Schema.Func) :=
  f.locals.head?.any fun localDecl => decide (localDecl.ty = .Int .U16)

def waiting (t : Store) : Calls.Nest.Parent :=
  ⟨⟨10,t,[],[],none⟩,[],some 0⟩

def put (t : Store) (v : Raw.Full.Value) : Store :=
  ⟨t.locals.set 0 v,t.retired,[]⟩

def receive (t : Store) (out : Machine.Nest.AnswerOf Raw.Window obs) : Calls.State :=
  let u := put t out.value
  let m := out.memory.calls
  let state := {u with retired := m.live.store.retired ++ u.retired}
  ⟨⟨10,state,[],[],none⟩,m.input,[],m.room+1⟩

theorem prepared (ok : Calls.prepare p f [] = some t) : t = fresh f := by
  simp only [Calls.prepare,init,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

theorem valid (h : Shape p f g t) : Calls.Nest.Valid p (waiting t) := by
  simp [Calls.Nest.Valid,waiting,h.caller,h.outer]

theorem delivered (h : Shape p f g t) (dst : destination f = true)
    (word : IntegerEntry.integer .U16 v) :
    Calls.resume (waiting t).caller (some 0) [] v = some (put t v) ∧
    typed p f (put t v) = true := by
  obtain ⟨x,rfl,fit⟩ := word
  have typedInit := h.outer
  rw [prepared h.ready] at typedInit ⊢
  cases loc : f.locals with
  | nil => simp [destination,loc] at dst
  | cons first rest =>
    simp only [destination,loc,List.head?_cons,Option.any_some,decide_eq_true_eq] at dst
    constructor
    · change Raw.Full.assign (fresh f) ⟨0,[]⟩ (number x .U16) = _
      simp [Raw.Full.assign,fresh,loc,put,locate,resolve,Raw.Full.get,Raw.Full.patch,
        Store.replace,guard,empty,Raw.Full.Value.owners,Kind.owns,List.replicate_succ]
    · simp only [typed,fresh,put,loc,List.length_cons,List.replicate_succ,List.set_cons_zero,
        List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at typedInit ⊢
      exact ⟨typedInit.1,by rw [dst];exact fit,typedInit.2.2⟩

theorem delivery (h : Shape p f g t) (dst : destination f = true)
    (ran : drive Raw.machine (Machine.engine obs) p g b n c
      ⟨Calls.boot g 8 (fresh g) b input,w,tape⟩ = .success out)
    (word : IntegerEntry.integer .U16 out.value) :
    Machine.Nest.delivery p (waiting t) out (receive t out) := by
  obtain ⟨slots,finish⟩ := ReturnSlots.slotsPreserved ran
  change ReturnSlots.slots out.memory.calls = some (8,Calls.viewsOf g,Calls.loansOf g) at slots
  have alone : out.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [ReturnSlots.slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq,Calls.loansOf,Calls.mutsOf,h.child] at slots
  have fn : p.fns[out.memory.calls.live.fid]? = some g := by rw [slots.1,h.callee]
  have back : out.memory.calls.live.back = [] := slots.2.2
  simp only [Calls.finish,fn,Bool.and_eq_true,back,List.map_nil,List.append_nil] at finish
  obtain ⟨written,typedStore⟩ := delivered h dst word
  constructor
  · simp only [Calls.answer,Calls.Nest.join,Calls.Nest.bindAct,Calls.Nest.extend,alone,
      List.isEmpty_nil,ite_true,fn,back,Calls.collect,bindOk,mustOk,reqOk,pureOk,
      Prod.exists,Bool.and_eq_true]
    exact ⟨g,rfl,[],out.memory.calls.live.store,rfl,(),⟨⟨finish.1.1.2,finish.1.2⟩,
      finish.2.1⟩,put t out.value,written,rfl⟩
  · simp only [Calls.shape,Calls.State.acts,receive,List.all_cons,h.caller]
    exact Bool.and_eq_true_iff.mpr ⟨typedStore,rfl⟩

#print axioms prepared
#print axioms valid
#print axioms delivered
#print axioms delivery
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
