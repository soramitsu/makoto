import LoanTraceBlock

/-! A model whose successful commands project to those of a second
model projects every successful evaluation at the very same fuel,
choice cursor and control label, including labelled jumps. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Control (Tree Model Done proceed)
variable {S T C O V : Type} {p : Schema.Program}

structure Projects (m : Model S O C V) (toModel : Model T O C V) (view : S → T) : Prop where
  op : ∀ c ops s t, m.run c ops s = some t → toModel.run c ops (view s) = some (view t)
  test : ∀ j s, toModel.test j (view s) = m.test j s
  result : ∀ j s, toModel.result j (view s) = m.result j s

def observe (view : S → T) (r : Done S V) : Done T V := ⟨r.label,view r.state,r.cursor⟩

theorem projects {m : Model S O C V} {m' : Model T O C V} {view : S → T}
    (law : Projects m m' view) {o : Nat → C} {n : Nat} {a : Tree O} {s : S}
    {i : Nat} {r : Done S V} (ok : Control.eval m o n a s i = some r) :
    Control.eval m' o n a (view s) i = some (observe view r) := by
  induction n generalizing a s i r with
  | zero => contradiction
  | succ n ih =>
    cases a with
    | skip | jump =>
      cases ok; rfl
    | stop j =>
      cases j with
      | none => cases ok; rfl
      | some j =>
        cases e : m.result j s <;> simp [Control.eval,e] at ok
        subst r
        simp [Control.eval,law.result,e,observe]
    | run ops =>
      cases e : m.run (o i) ops s <;> simp [Control.eval,e] at ok
      subst r
      simp [Control.eval,law.op _ _ _ _ e,observe,proceed]
    | branch j yes no =>
      cases e : m.test j s <;> simp [Control.eval,e] at ok
      simp [Control.eval,law.test,e,ih ok]
    | seq a b =>
      cases e : Control.eval m o n a s i with
      | none => simp [Control.eval,e] at ok
      | some r' =>
        obtain ⟨exit,t,k⟩ := r'
        cases exit with
        | normal =>
          simp [Control.eval,e] at ok
          simp [Control.eval,ih e,observe,ih ok]
        | ret | jump =>
          simp [Control.eval,e] at ok
          subst r
          simp [Control.eval,ih e,observe]
    | loop h j body =>
      cases ops : m.run (o i) h s with
      | none => simp [Control.eval,ops] at ok
      | some t =>
        have applied := law.op _ _ _ _ ops
        cases test : m.test j t with
        | none => simp [Control.eval,ops,test] at ok
        | some b =>
          cases b with
          | false =>
            simp [Control.eval,ops,test] at ok
            subst r
            simp [Control.eval,applied,law.test,test,observe,proceed]
          | true =>
            cases e : Control.eval m o n body t (i+1) with
            | none => simp [Control.eval,ops,test,e] at ok
            | some r' =>
              obtain ⟨exit,u,k⟩ := r'
              cases exit with
              | normal =>
                simp [Control.eval,ops,test,e] at ok
                simp [Control.eval,applied,law.test,test,ih e,observe,ih ok]
              | ret =>
                simp [Control.eval,ops,test,e] at ok
                subst r
                simp [Control.eval,applied,law.test,test,ih e,observe]
              | jump leave depth =>
                cases depth with
                | succ d =>
                  cases leave <;> simp [Control.eval,ops,test,e] at ok <;> subst r <;>
                    simp [Control.eval,applied,law.test,test,ih e,observe]
                | zero =>
                  cases leave with
                  | false =>
                    simp [Control.eval,ops,test,e] at ok
                    simp [Control.eval,applied,law.test,test,ih e,observe,ih ok]
                  | true =>
                    simp [Control.eval,ops,test,e] at ok
                    subst r
                    simp [Control.eval,applied,law.test,test,ih e,observe,proceed]

theorem monitored : Projects (both p) (model p) id :=
  ⟨fun _ _ _ _ good => (separate good).1,fun _ _ => rfl,fun _ _ => rfl⟩

theorem original : Projects (both p) (Structured.model merged) State.frame :=
  ⟨fun _ _ _ _ good => (separate good).2,fun _ _ => rfl,fun _ _ => rfl⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
