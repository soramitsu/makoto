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
    simp [binder, recorded, declaration, bind_assoc, ih, bindingText, String.join_cons,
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

/-- The frame of `statement` sequences all name, carrier and term operations in the same
monad as the specification. This includes printer state and a failure of an operation.
`strict_run` below relates a failure to the flag that the program tests at the end. -/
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

private theorem names_loop (openName : B → m String) (bs : List B) (names : List String) :
    bs.foldlM (fun names b => do return recorded names (← openName b)) names = (do
      let more ← bs.mapM openName
      pure (names ++ more)) := by
  induction bs generalizing names with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldlM_cons, List.mapM_cons, bind_assoc, pure_bind, ih]
    simp [recorded, -bind_pure_comp]

/-- `printed_names` opens the same binders in a second run and prints no carrier. A carrier
has no binder, so printing it leaves the state of the names alone. Then the second run
reports the names that stand in the statement. -/
theorem printed_names_agree (openName : B → m String) (printCarrier : C → m String)
    (silent : ∀ c, (printCarrier c >>= fun _ => pure ()) = (pure () : m Unit)) (bs : List (B × C)) :
    printedNames openName (bs.map Prod.fst) = (do
      let declarations ← bs.mapM (declaration openName printCarrier)
      pure (declarations.map Prod.fst)) := by
  have skip {α : Type} (c : C) (x : m α) : (printCarrier c >>= fun _ => x) = x := by
    have step := congrArg (fun y => y >>= fun _ => x) (silent c)
    simpa [bind_assoc, -bind_pure_comp] using step
  rw [printedNames, names_loop]
  simp only [List.nil_append]
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.mapM_cons, declaration, bind_assoc, pure_bind, skip]
    refine bind_congr fun n => ?_
    have next := congrArg (fun y => y >>= fun names => pure (n :: names)) ih
    simpa [bind_assoc, -bind_pure_comp] using next

/-! The printer notes a failure in a flag and goes on. `statement` tests the flag once,
after the claim. -/

section Failure
variable {S α β : Type}

abbrev Flagged (S : Type) := StateT (S × Bool) Id

/-- The answer of a run from a clean flag. Text behind a failure is never used. -/
def strict (x : Flagged S α) : StateT S Option α := fun s =>
  if (x (s, false)).2.2 then none else some ((x (s, false)).1, (x (s, false)).2.1)

/-- No operation of the printer clears the flag. -/
def Sticky (x : Flagged S α) : Prop := ∀ s, (x (s, true)).2.2 = true

theorem strict_pure (a : α) : strict (S := S) (pure a) = pure a := rfl

theorem strict_bind (x : Flagged S α) (f : α → Flagged S β) (keep : ∀ a, Sticky (f a)) :
    strict (x >>= f) = strict x >>= fun a => strict (f a) := by
  funext s
  have step : (x >>= f) (s, false) = f (x (s, false)).1 (x (s, false)).2 := rfl
  change strict (x >>= f) s = (strict x s).bind fun p => strict (f p.1) p.2
  simp only [strict, step]
  rcases x (s, false) with ⟨a, next, bad⟩
  cases bad
  · simp
  · simp [keep a next]

theorem Sticky.bind {x : Flagged S α} {f : α → Flagged S β} (hx : Sticky x)
    (hf : ∀ a, Sticky (f a)) : Sticky (x >>= f) := by
  intro s
  change (f (x (s, true)).1 (x (s, true)).2).2.2 = true
  have bad := hx s
  rcases result : x (s, true) with ⟨a, next, flag⟩
  rw [result] at bad
  cases bad
  exact hf a next

theorem Sticky.pure (a : α) : Sticky (S := S) (Pure.pure a) := fun _ => rfl

theorem Sticky.mapM {f : α → Flagged S β} (hf : ∀ a, Sticky (f a)) (xs : List α) :
    Sticky (xs.mapM f) := by
  induction xs with
  | nil => exact Sticky.pure _
  | cons x rest ih =>
    rw [List.mapM_cons]
    exact (hf x).bind fun _ => ih.bind fun _ => Sticky.pure _

theorem strict_mapM (f : α → Flagged S β) (hf : ∀ a, Sticky (f a)) (xs : List α) :
    strict (xs.mapM f) = xs.mapM fun a => strict (f a) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons, List.mapM_cons,
      strict_bind _ _ fun _ => (Sticky.mapM hf rest).bind fun _ => Sticky.pure _]
    refine bind_congr fun _ => ?_
    rw [strict_bind _ _ fun _ => Sticky.pure _, ih]
    rfl

/-- Testing the flag after the claim gives the same answer as stopping at the first failed
operation. -/
theorem strict_run (openName : B → Flagged S String) (printCarrier : C → Flagged S String)
    (printTerm : T → Flagged S String) (named : ∀ b, Sticky (openName b))
    (typed : ∀ c, Sticky (printCarrier c)) (written : ∀ t, Sticky (printTerm t))
    (bs : List (B × C)) (hs : List T) (claim : T) :
    strict (run openName printCarrier printTerm bs hs claim) =
      run (fun b => strict (openName b)) (fun c => strict (printCarrier c))
        (fun t => strict (printTerm t)) bs hs claim := by
  have one : ∀ d, Sticky (declaration openName printCarrier d) := fun d =>
    (named d.1).bind fun _ => (typed d.2).bind fun _ => Sticky.pure _
  have each (d : B × C) : strict (declaration openName printCarrier d) =
      declaration (fun b => strict (openName b)) (fun c => strict (printCarrier c)) d := by
    unfold declaration
    rw [strict_bind _ _ fun _ => (typed d.2).bind fun _ => Sticky.pure _]
    refine bind_congr fun _ => ?_
    rw [strict_bind _ _ fun _ => Sticky.pure _]
    rfl
  rw [run_agrees, run_agrees]
  rw [strict_bind _ _ fun _ => (Sticky.mapM written hs).bind fun _ =>
    (written claim).bind fun _ => Sticky.pure _, strict_mapM _ one]
  simp only [each]
  refine bind_congr fun _ => ?_
  rw [strict_bind _ _ fun _ => (written claim).bind fun _ => Sticky.pure _, strict_mapM _ written]
  refine bind_congr fun _ => ?_
  rw [strict_bind _ _ fun _ => Sticky.pure _]
  rfl

end Failure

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
