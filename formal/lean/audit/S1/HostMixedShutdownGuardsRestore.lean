import HostMixedShutdownGuardsObserve

/-! Keep a caller's samples distinct from the current invocation.
    Nested calls may change the active row. The first return to
    the outer caller restores its original samples. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}

structure Caller where
  frame : Raw.Frame Block
  below : List (Raw.Frame Block)
  watch : Watch

variable {x : Caller} {q : Config Block}

def Caller.held (x : Caller) (saved : List (Raw.Frame Block))
    (rows : List (List Previous)) : Prop :=
  ∃ extra top, saved = extra ++ x.frame::x.below ∧
    rows = top ++ x.watch.here::x.watch.callers ∧ extra.length = top.length

def Caller.kept (x : Caller) (q : Config Block) (s : Watch) : Prop :=
  x.held q.saved s.callers ∨ (q.live.fid = x.frame.fid ∧ s = x.watch)

theorem Caller.act (held : x.held q.saved s.callers)
    (go : (Raw.act source b q op).status = .running) :
    x.kept (Raw.act source b q op).state (s.change q.live.fid op) := by
  cases op with
  | next | enter | loop => exact .inl held
  | switch | fault => contradiction
  | jump d leave =>
    simp only [Raw.act] at go ⊢
    split at go <;> try contradiction
    cases d <;> cases leave <;> exact .inl held
  | call fid lock fold code =>
    simp only [Raw.act] at go ⊢
    split at go <;> try contradiction
    rename_i room
    rw [if_neg room]
    obtain ⟨extra,top,before,rows,length⟩ := held
    left
    refine ⟨q.live::extra,s.here::top,?_,?_,by simp [length]⟩
    · simp [before]
    simp [Watch.change,rows]
  | ret =>
    obtain ⟨extra,top,before,rows,length⟩ := held
    simp only [Raw.act,before,Watch.change,rows]
    cases extra <;> cases top <;> simp only [List.length_nil,List.length_cons] at length <;>
      try omega
    · right
      exact ⟨rfl,rfl⟩
    rename_i f frames y ys
    left
    exact ⟨frames,ys,rfl,rfl,by omega⟩

variable {r : Watch} {data : Full.Store}

theorem Caller.step (held : x.held q.saved s.callers)
    (go : (Raw.step source p b a q).status = .running)
    (hit : s.check p q data a = some r) :
    x.kept (Raw.step source p b a q).state r := by
  simp only [Watch.check,Option.pure_def] at hit
  unfold Raw.step at go ⊢
  cases stack : q.live.stack with
  | nil => rw [stack] at go;contradiction
  | cons frame tail =>
    rw [stack] at go hit
    cases frame with
    | block xs =>
      cases xs with
      | nil => cases hit;exact .inl held
      | cons stmt rest =>
        simp only [dispatch,source,uncons,fetch] at go ⊢
        split at go <;> try contradiction
        rename_i free
        simp only [free,Bool.false_eq_true,if_false,Option.some.injEq] at hit ⊢
        subst r
        split at go <;> try contradiction
        rename_i left
        rw [if_neg left]
        apply Caller.act _ go
        exact held
    | loop l phase fresh =>
      have rows : r.callers = s.callers := by
        cases phase with
        | top | body => cases hit;rfl
        | head =>
          simp only at hit
          split at hit
          · split at hit <;> try contradiction
            simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hit
            obtain ⟨_,_,_,_,rfl⟩ := hit
            rfl
          cases hit
          rfl
      left
      rw [rows]
      cases phase <;> simp only [dispatch,phaseStep] <;> (repeat' split) <;> exact held

#print axioms Caller.act
#print axioms Caller.step
end Makoto.S1.Raw.EchoBudget.Guards
