import FrameSlotReverse

/-! Dropping the storage tags and taking a driver step commute.
    The statement and cursor equalities include both successes and
    errors, even for unreachable stacks. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem dispatchView (p : Program) (n : Nat) (s : Locals) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Activation) (a : TStmt) :
    (statement p n s k l rest a).map Machine.project =
      Cursor.statement p n (view s) k l (rest.map Activation.project) a := by
  cases a with
  | letv d e =>
    cases eval : rvalue s e with
    | none =>
      have miss := (rvalueView s e).symm
      rw [eval,Option.map_none,Option.map_eq_none_iff] at miss
      simp [statement,Cursor.statement,eval,miss]
    | some pair =>
      rcases pair with ⟨x,t⟩
      obtain ⟨r,got,val,same⟩ := evaluated eval
      simp only [statement,Cursor.statement,eval,got,val,Option.bind_eq_bind,
        Option.bind_some,← same,← storeView]
      cases store t d x <;> rfl
  | assign pl o =>
    simp only [statement,Cursor.statement,Option.bind_eq_bind]
    rw [← Option.bind_assoc,← writeView]
    cases assign s pl o <;> rfl
  | bounds d o pl =>
    simp only [statement,Cursor.statement,Option.bind_eq_bind,← boundsView,
      Option.map_bind,Option.bind_map,Option.pure_def,Function.comp_def,Option.map_some,
      Machine.project,List.map_cons,Activation.project]
  | branch o yes no =>
    cases test : Cursor.flag (view s) o with
    | none => simp [statement,Cursor.statement,test]
    | some b =>
      cases b <;> simp [statement,Cursor.statement,test,Machine.project,Activation.project]
  | loop h o b => rfl
  | call d id args =>
    simp only [statement,Cursor.statement,Option.bind_eq_bind,← bindView,
      Option.map_bind,Option.bind_map,Option.pure_def,Function.comp_def,Option.map_some,
      Machine.project,List.map_cons,List.length_map,Binding.project,freshFrame]
    rfl
  | ret o =>
    simp only [statement,Cursor.statement,Option.bind_eq_bind,Option.map_bind,Function.comp_def,
      finishView]

theorem stepView (p : Program) (x : Machine) :
    (next p x).map Machine.project = Cursor.next p x.project := by
  cases x with
  | returned => rfl
  | active n frames =>
    cases frames with
    | nil => rfl
    | cons top rest =>
      rcases top with ⟨s,k,l⟩
      cases k with
      | nil => rfl
      | cons c k =>
        simp only [Machine.project,List.map_cons,Activation.project]
        cases c with
        | block stmts pc =>
          by_cases done : pc = stmts.length
          · simp [next,Cursor.next,done,Machine.project,Activation.project]
          simp only [next,Cursor.next,done,↓reduceIte,Option.bind_eq_bind,Option.map_bind,
            Function.comp_def,dispatchView]
        | loop h o b phase =>
          cases phase with
          | top =>
            simp only [next,Cursor.next,Option.bind_eq_bind,Option.map_bind,Option.pure_def,
              Function.comp_def,Option.map_some,Machine.project,List.map_cons,Activation.project]
          | head =>
            cases test : Cursor.flag (view s) o with
            | none => simp [next,Cursor.next,test]
            | some b =>
              cases b <;> simp [next,Cursor.next,test,Machine.project,Activation.project]
          | body => rfl

theorem unavailable (p : Program) (x : Machine) :
    next p x = none ↔ Cursor.next p x.project = none := by
  rw [← stepView,Option.map_eq_none_iff]

theorem liftStep {p : Program} {x : Machine} {y : Cursor.Machine}
    (ran : Cursor.next p x.project = some y) :
    ∃ z, next p x = some z ∧ z.project = y :=
  Option.map_eq_some_iff.mp ((stepView p x).trans ran)

end NativeProof.Frames.Storage
