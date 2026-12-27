import HostLeafLogic
import HostFlowPositions

/-! An ordinary callee of a host entry executes under the same call engine.
    Host effects stay unchanged throughout the callee. A return delivers
    the typed value to the saved caller and resumes its continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {g f : Func} {c : Raw.Config Window} {m : Calls.State}
  {obs : Machine.Obs} {w : Effects.World} {b : Raw.Budget} {root : Origin}
  {slots : List Nat} {I : Continue Window} {Q : Machine.Goal Window}

private theorem quietStep (quiet : Goal.Quiet c.live.stack)
    (rs : Machine.Tape obs) :
    Full.effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack =
      Machine.ordinary ⟨m,w,rs⟩ (Full.effectAt machine Calls.engine p f m c.live.stack) := by
  cases top : c.live.stack with
  | nil => rfl
  | cons e k =>
    cases e with
    | loop l phase => cases phase <;> rfl
    | block x =>
      simp only [effectAt]
      cases found : machine.fetch x with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        have clear : Machine.marked p stmt.kind = false := by
          have no := quiet x k stmt next top found
          cases eq : stmt.kind <;> try rfl
          exact absurd eq (no _ _ _ _)
        simp only [Machine.engine,Machine.perform,clear,Bool.false_eq_true,if_false]
        rfl

variable [Meaning]

/-- A suspended parent and an ordinary callee with no exclusive loans.
    The parent continuation can depend on data and host world. -/
def Child (p : Schema.Program) (I : Continue Window) (c : Raw.Config Window) (m : Calls.State)
    (w : Effects.World) : Prop :=
  ∃ g vs up caller frames saved, p.fns[m.live.fid]? = some g ∧ (∀ q ∈ g.params, q.mode ≠ .RefMut) ∧
    c.saved = caller::frames ∧ m.saved = up::saved ∧ m.live.back = [] ∧
    Leaf p g (Goal.Promises p g vs) c m.live.store ∧
    ∀ v t u, Static.Has p false g.ret v → Goal.Promises p g vs t v →
      Goal.Delivered [] up.store t m.live.dst v u →
      Calls.shape p ⟨{up with store := u},m.input,saved,m.room+1⟩ = true →
      ∀ n, I ⟨caller,frames,n⟩ ⟨{up with store := u},m.input,saved,m.room+1⟩ w

def continuing (p : Schema.Program) (I : Continue Window) (saved : List Calls.Act) : Continue Window :=
  fun c m w => I c m w ∨ m.saved = saved ∧ Child p I c m w

private theorem delivered {up : Calls.Act} {dst : Option Nat} {v : Full.Value} {u t : Store}
    (put : Calls.resume up dst [] v = some u) :
    Goal.Delivered [] up.store t dst v {u with retired := t.retired ++ u.retired} := by
  simp only [Calls.resume,Calls.restore,Option.bind_eq_bind,Option.bind_some] at put
  refine ⟨up.views,up.store,rfl,?_⟩
  cases dst with
  | none =>
    simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at put
    obtain ⟨_,_,rfl⟩ := put
    rfl
  | some l =>
    simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at put
    obtain ⟨_,_,put⟩ := put
    exact ⟨u,(Goal.assignSlot put).2,rfl⟩

theorem childProgress (selected : selection p slots = true) (inv : Inv slots.contains root p b c m)
    (child : Child p I c m w) (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (continuing p I m.saved) c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨g,vs,up,caller,cs,ms,fn,plain,frames,saved,back,leaf,resume⟩ := child
  cases leaf with
  | move quiet safe stack next done =>
    have progress := advance (f := f) (closedCalls selected) inv fresh w rs
    rw [quietStep quiet rs] at progress ⊢
    cases eff : effectAt machine Calls.engine p f m c.live.stack with
    | error e =>
      exact fun named => safe e (Goal.sameFault quiet fn eff named) named
    | ok d =>
      rw [eff] at progress
      have shape : Calls.shape p d.data = true := progress.1
      rcases Goal.sameStep quiet fn eff with
        ⟨e,ran,rfl,none⟩ | ⟨x,k,stmt,y,arg,v,t,top,found,kind,ran,answer,_⟩
      · have typed := Goal.actTyped (S := (Calls.lifted m e).data) shape fn
        simp only [Machine.ordinary,Calls.lifted,localGoal,none]
        exact .inr ⟨rfl,g,vs,up,caller,cs,ms,fn,plain,(stack e ran none typed b fresh).trans frames,
          saved,back,next e ran none typed b fresh,resume⟩
      · have post := done _ v ran rfl (Goal.noKept plain)
        simp only [Calls.answer,saved,back,Calls.collect,bindOk,mustOk,reqOk,pureOk,
          Prod.exists,Bool.and_eq_true,Option.some.injEq,Prod.mk.injEq] at answer
        obtain ⟨g',fn',_,_,⟨rfl,rfl⟩,_,⟨_,fit⟩,u,put,rfl⟩ := answer
        rw [fn] at fn'
        cases fn'
        have returned : (Raw.step machine p b {} c).state = ⟨caller,cs,c.ticks+1⟩ := by
          obtain ⟨kind',site,sp⟩ := stmt
          cases kind
          rw [Static.fetched' top found (Goal.ticking fresh top found) rfl]
          simp only [Raw.plan,Bool.false_eq_true,if_false,Raw.act,frames]
        simp only [Machine.ordinary,localGoal,returned]
        exact .inl (resume v t _ (Static.fitsHas fit) post (delivered put) shape _)

def extend (p : Schema.Program) (I : Continue Window) : Continue Window :=
  fun c m w => I c m w ∨ Child p I c m w

theorem childStep (selected : selection p slots = true) (inv : Inv slots.contains root p b c m)
    (child : Child p I c m w) (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (extend p I) c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  have step := childProgress (Q := Q) (f := f) selected inv child fresh rs
  cases e : effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack with
  | error => rw [e] at step; exact step
  | ok d =>
    rw [e] at step
    simp only [localGoal] at step ⊢
    cases answer : d.result <;> rw [answer] at step
    · exact step.imp_right And.right
    · exact step

end Makoto.S1.HostLive.StaticFlow.Sequence
