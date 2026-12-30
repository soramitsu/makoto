import DataErasedCurrencyForms

/-! Establish the original specification equations, including both
    branches of the two sequence recurrences, under one meaning. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Little
open Varint (x env)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000
attribute [local instance] money

variable {p : Program} {ρ : Valuation} {a b c d : Image}
    {n l h s : Term}

theorem isDigit : (digit n).holds p ρ ↔ Digit (n.val p ρ) := judgedYes

theorem areDigits : (digits s l h).holds p ρ ↔
    Digits (s.val p ρ).children (l.val p ρ).num (h.val p ρ).num := judgedYes

theorem decimal : (dec s l h).val p ρ =
    Image.int (decode (s.val p ρ).children (l.val p ρ).num (h.val p ρ).num) := rfl

theorem runAt : (run s n).val p ρ = counted (s.val p ρ).children (n.val p ρ) := rfl

theorem length : (integer s).val p ρ =
    Image.int (count (s.val p ρ).children (s.val p ρ).children.length) := countInt _ _

theorem wellFormed : (formed s).holds p ρ ↔ Formed (s.val p ρ).children := judgedYes
theorem accepts : (accepted s).holds p ρ ↔ Accepted (s.val p ρ).children := judgedYes
theorem result : (Formatter.canonical s).holds p ρ ↔ Canonical (s.val p ρ).children := judgedYes
theorem amountOf : (Formatter.amount s).val p ρ = .int (amount (s.val p ρ).children) := rfl
theorem width : (Formatter.width n).val p ρ = .int (Decimal.width (n.val p ρ).num) := rfl

theorem digitsEq : digitsBody.val p (env a b c d) = judged (Digits a.children b.num c.num) := by
  simp only [digitsBody,Term.valTest,Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.valLen,
    Term.holdsAll,Term.imp,Term.holdsImp,Term.holdsLt,isDigit,Formatter.pointer,Term.valVar,
    Term.valInt,Valuation.same,Image.numInt,x,env,Digits]
  apply congrArg judged
  apply propext
  constructor
  · rintro (e|⟨bounds,all⟩)
    · exact .inl e
    exact .inr ⟨bounds,fun i h => all (.int i) .math h⟩
  · rintro (e|⟨bounds,all⟩)
    · exact .inl e
    refine .inr ⟨bounds,?_⟩
    intro v fit
    cases fit with
    | @math i => exact all i

theorem decEq : decBody.val p (env a b c d) = .int (decode a.children b.num c.num) := by
  simp only [decBody,Term.valIte,Term.holdsLe,Term.holdsOr,Term.holdsLt,Term.holdsGt,
    Term.valLen,decimal,Formatter.pointer,Formatter.minus,Term.valInt,Term.valVar,Term.valBin,
    numeric,Image.numInt,x,env]
  conv => rhs; rw [decode]
  split
  · rfl
  split <;> rfl

def guard (s n : Term) :=
  let before := Formatter.minus n 1
  ((n.le (.len s)).and ((run s before).eq before)).and (digit (Formatter.read s before))

theorem guardEq : (guard s n).holds p ρ ↔
    ((n.val p ρ).num ≤ (s.val p ρ).children.length ∧
      count (s.val p ρ).children ((n.val p ρ).num-1) = (n.val p ρ).num-1) ∧
      Digit (cell (s.val p ρ).children ((n.val p ρ).num-1)) := by
  simp [guard,runAt,countInt,isDigit,Formatter.pointer,Formatter.minus,numeric]

theorem runEq : runBody.val p (env a b c d) = counted a.children b := by
  change (Term.ite ((x 1).le (.int 0)) (.int 0) (.ite (guard (x 0) (x 1))
    (x 1) (run (x 0) (Formatter.minus (x 1) 1)))).val p (env a b c d) = _
  rw [Term.valIte,Term.valIte,propext guardEq]
  simp only [Term.holdsLe,runAt,countInt,Formatter.minus,
    Term.valInt,Term.valVar,Term.valBin,numeric,Image.numInt,x,env]
  simp [counted]
  grind

theorem formedEq : formedBody.val p (env a b c d) = judged (Formed a.children) := by
  simp only [formedBody,Term.valTest,Term.holdsAnd,Term.holdsOr,Term.holdsEq,Term.holdsLe,
    Formatter.nonzero,Term.holdsNe,Term.valLen,length,areDigits,Formatter.pointer,
    Formatter.plus,Term.valInt,Term.valVar,Term.valBin,numeric,Image.numInt,x,env,Formed]
  simp [Image.int]
  rfl

theorem amountEq : amountBody.val p (env a b c d) = .int (amount a.children) := by
  simp only [amountBody,Term.valIte,Term.holdsLe,Term.holdsEq,Term.valLen,length,decimal,
    Formatter.plus,Formatter.minus,Term.valInt,Term.valVar,Term.valBin,numeric,Image.numInt,x,env,amount]
  simp [length,env,Image.int]
  split
  · rfl
  split <;> rfl

theorem acceptedEq : acceptedBody.val p (env a b c d) = judged (Accepted a.children) := by
  simp only [acceptedBody,Term.valTest,Term.holdsAnd,Term.holdsLt,Term.holdsLe,wellFormed,
    amountOf,Term.valInt,Term.valVar,Image.numInt,x,env,Accepted]

theorem canonicalEq : canonicalBody.val p (env a b c d) = judged (Canonical a.children) := by
  simp only [canonicalBody,Term.valTest,Term.holdsAnd,Term.holdsEq,Term.valLen,accepts,
    Formatter.plus,length,Term.valInt,Term.valVar,Term.valBin,numeric,Image.numInt,x,env,Canonical]
  simp [Image.int]

theorem widthEq : Decimal.body.val p (env a b c d) = .int (Decimal.width a.num) := by
  change (Term.ite ((x 0).lt (.int 10)) (.int 1)
      (Formatter.plus (Formatter.width (Formatter.divBy (x 0) 10)) 1)).val p (env a b c d) = _
  simp [Term.valIte,Formatter.plus,width,Formatter.divBy,numeric,x,env]
  by_cases low : a.num < 10
  · rw [if_pos low,Decimal.small low]
  · rw [if_neg low,Decimal.step (n := a.num) (by omega)]

theorem equations (ok : definitions p = true) : ∀ i ∈ [0,1,2,3,4,5,6,7,8], Equation p i := by
  simp only [definitions,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨equation a (fun _ _ _ _ => rfl),equation b (fun _ _ _ _ => digitsEq),
    equation c (fun _ _ _ _ => decEq),equation d (fun _ _ _ _ => runEq),
    equation e (fun _ _ _ _ => formedEq),equation f (fun _ _ _ _ => amountEq),
    equation g (fun _ _ _ _ => acceptedEq),equation h (fun _ _ _ _ => canonicalEq),
    equation i (fun _ _ _ _ => widthEq),fun _ => trivial⟩

#print axioms equations
#print axioms digitsEq
#print axioms decEq
#print axioms runEq
#print axioms amountEq
end Makoto.S1.Raw.Full.Goal.Erased.Currency
