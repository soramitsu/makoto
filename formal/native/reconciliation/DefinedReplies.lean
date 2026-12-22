import ExecutionWrites

/-! A missing reply is different from a successful zero. Require the
partial interface on the guards, the active values and the width.
The unselected arm of a conditional expression is not consulted. -/
namespace NiuePay.DefinedReplies
open ExecutionWrites
set_option autoImplicit false

abbrev Interface := String → List Int → Option Int

structure Input where
  word : Nat
  passed : Bool
  answer : Interface

def total (i : Input) (defaultValue : Int) : Frame :=
  ⟨i.word,i.passed,fun k args => (i.answer k args).getD defaultValue⟩

def read (i : Input) := eval (total i 0) false

def defined (i : Input) : Expr → Prop
  | .num _ | .field _ => True
  | .slice _ _ _ x | .signed _ x => defined i x
  | .join _ x y | .extend _ x y | .bin _ x y => defined i x ∧ defined i y
  | .ite q a b => defined i q ∧ if test (read i q) then defined i a else defined i b
  | .oracle k n a b d e f =>
    defined i a ∧ defined i b ∧ defined i d ∧ defined i e ∧ defined i f ∧
      ∃ v, i.answer k ([read i a,read i b,read i d,read i e,read i f].take n) = some v

theorem same (i : Input) (u : Int) (x : Expr) (h : defined i x) :
    eval (total i u) false x = read i x := by
  unfold read
  induction x with
  | num | field => rfl
  | slice lo w h' a ih => rw [eval,eval,ih h]
  | signed w a ih => rw [eval,eval,ih h]
  | join w a b ia ib | extend w a b ia ib | bin w a b ia ib =>
    simp only [defined] at h
    rw [eval,eval,ia h.1,ib h.2]
  | ite q a b iq ia ib =>
    simp only [defined,read] at h
    rw [eval,eval,iq h.1]
    split
    · next yes => exact ia ((if_pos yes).mp h.2)
    · next no => exact ib ((if_neg no).mp h.2)
  | oracle k n a b d e f ia ib id' ie if' =>
    simp only [defined,read] at h
    obtain ⟨ha,hb,hd,he,hf,v,hv⟩ := h
    rw [eval,eval,ia ha,ib hb,id' hd,ie he,if' hf]
    simp only [total] at hv ⊢
    rw [hv]
    rfl

def allowed (i : Input) (w : Write) :=
  defined i w.active ∧ (test (read i w.active) = true → defined i w.value)

def supported (i : Input) (t : Trace) :=
  (∀ w ∈ t.events, allowed i w) ∧
    match t.kind with | .bits width => defined i width | _ => True

theorem last (i : Input) (u : Int) (ws : List Write) (n : Nat)
    (ok : ∀ w ∈ ws, allowed i w) :
    winner (total i u) ws n = winner (total i 0) ws n := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih =>
    have hw := ok w (by simp)
    rw [winner,winner,ih _ (fun a h => ok a (by simp [h])),same _ _ _ hw.1]
    cases winner (total i 0) ws (n+1) with
    | some => rfl
    | none =>
      change (if test (read i w.active) then _ else _) =
        (if test (read i w.active) then _ else _)
      split
      · next yes => rw [same _ _ _ (hw.2 yes)]; rfl
      · rfl

theorem independent (i : Input) (u : Int) (t : Trace) (ok : supported i t) (c : Bool) :
    observe (total i u) c t = observe (total i 0) false t := by
  have r (n : Int) :
      result (total i u) false n t.kind = result (total i 0) false n t.kind := by
    have h := ok.2
    cases e : t.kind <;> try rfl
    rw [e] at h
    rw [result,result,same i u _ h]
    rfl
  have a : observe (total i u) false t = observe (total i 0) false t := by
    simp only [observe,Bool.false_eq_true,↓reduceIte,last _ _ _ _ ok.1,r]
    rfl
  cases c
  · exact a
  · exact (equal _ _).trans a

theorem absent (i : Input) (k : String) (missing : i.answer k [] = none) :
    ¬defined i (.oracle k 0 (.num 0) (.num 0) (.num 0) (.num 0) (.num 0)) := by
  simp [defined,missing]

#print axioms same
#print axioms last
#print axioms independent
#print axioms absent
end NiuePay.DefinedReplies
