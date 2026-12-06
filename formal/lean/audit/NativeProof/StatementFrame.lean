import audit.NativeProof.StatementFrameSource
import audit.NativeProof.StatementPrinter

namespace NativeProof.StatementFrame

open StatementFrameSource

variable {m : Type → Type} [Monad m] [LawfulMonad m] {B C T : Type}

def declaration (openName : B → m String) (printCarrier : C → m String)
    (decl : B × C) : m (String × String) := do
  return (← openName decl.1, ← printCarrier decl.2)

private def bindingText : String × String → String := fun p => " (" ++ p.1 ++ " : " ++ p.2 ++ ")"

private def premiseText (indent : String) : String × Nat → String := fun p =>
  indent ++ "(h" ++ toString (p.2 + 1) ++ " : " ++ p.1 ++ ") →\n"

private theorem binder_loop (openName : B → m String) (printCarrier : C → m String)
    (bs : List (B × C)) (out : String) (names : List String) :
    bs.foldlM (binder openName printCarrier) (out, names) = (do
      let ds ← bs.mapM (declaration openName printCarrier)
      pure (out ++ String.join (ds.map bindingText), names ++ ds.map Prod.fst)) := by
  induction bs generalizing out names with
  | nil => simp [String.join]
  | cons p rest ih =>
    cases p
    simp [binder, declaration, bind_assoc, ih, bindingText, String.join_cons,
      String.append_assoc, List.append_assoc, -bind_pure_comp]

private theorem premise_loop (printTerm : T → m String) (indent : String) (hs : List T)
    (k : Nat) (out : String) :
    premises printTerm indent hs k out = (do
      let ss ← hs.mapM printTerm
      pure (out ++ String.join ((ss.zipIdx k).map (premiseText indent)))) := by
  induction hs generalizing k out with
  | nil => simp [premises, String.join]
  | cons h rest ih =>
    simp [premises, bind_assoc, ih, premiseText, String.join_cons,
      String.append_assoc, -bind_pure_comp]

/-- The Rust frame sequences all name, carrier and term operations in the same monad as
the specification. This includes printer state and the first printing error. -/
theorem run_agrees (openName : B → m String) (printCarrier : C → m String) (printTerm : T → m String)
    (bs : List (B × C)) (hs : List T) (claim : T) :
    run openName printCarrier printTerm bs hs claim = (do
      let declarations ← bs.mapM (declaration openName printCarrier)
      let assumptions ← hs.mapM printTerm
      let conclusion ← printTerm claim
      pure (StatementPrinter.frame declarations assumptions conclusion, declarations.map Prod.fst)) := by
  cases bs with
  | nil =>
    simp [run, premise_loop, StatementPrinter.frame, bind_assoc, -bind_pure_comp]
    unfold premiseText
    simp
  | cons b rest =>
    rw [run]
    simp only [List.isEmpty_cons, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
    rw [binder_loop]
    simp [StatementPrinter.frame, declaration, bind_assoc, premise_loop, bindingText,
      -bind_pure_comp, String.append_assoc, String.join_cons]
    unfold premiseText bindingText
    have prefixSpace (s : String) : "  " ++ ("(h" ++ s) = "  (h" ++ s := by
      rw [← String.append_assoc]
      rfl
    simp [String.append_assoc, prefixSpace]

-- These controls also compute the emitted bytes and the returned binder names.
example : run (m := Id) pure pure pure [("x", "Int"), ("y", "Bool")]
    ["P x", "Q y"] "R" =
    ("∀ (x : Int) (y : Bool),\n  (h1 : P x) →\n  (h2 : Q y) →\n  R", ["x", "y"]) := rfl

example : run (m := Id) (B := String) (C := String) pure pure pure [] ["P"] "Q" =
    ("(h1 : P) →\nQ", []) := rfl

private def visit (s : String) : Except String String :=
  if s == "good" then .ok s else .error s

example : run (B := String) (C := String) pure pure visit [] ["good", "bad premise"] "bad claim" =
    .error "bad premise" := rfl

example : run (B := String) (C := String) pure pure visit [] ["good"] "bad claim" =
    .error "bad claim" := rfl

end NativeProof.StatementFrame
