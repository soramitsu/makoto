import EchoExampleBounds
import EchoPortLiteral

/-! The two parser examples contain applications of both specification
    functions inside a match on the proposed result. Check the literal
    byte domain and compare with the actual decimal recurrence. -/
namespace Makoto.S1.Raw.Full.Goal.EchoExamples
open Schema EchoRows EchoPortLiteral MakotoPkg.m_echo
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def clause (xs : List Int) (n : Int) : Term :=
  let x := EchoPortLiteral.literal xs
  let valid := Term.app 1 (.cons x .nil)
  let val := Term.app 0 (.cons x (.cons (.len x) .nil))
  let out := output (some n)
  .pick resultTy (some 1) (some 1) out
    (.bin .and valid (.bin .eq (.var (.bound 1)) val))
    (.pick resultTy (some 0) none out (.not valid) (.prop false))

variable {p : Program} {ρ : Valuation} {t : Term} {r : Bool} {xs : List Int} {n : Int}

theorem clauseIff [m : Meaning] (model : EchoModel.Exact m) (valid : EchoParse.Bytes xs) :
    (clause xs n).holds p ρ ↔ answer xs = some n := by
  have dec : ∀ k : Int, Meaning.value 0 [imageList xs,.int k] = .int (sf_decimal xs k) :=
    (model xs valid).1
  have port : Meaning.truth 1 [imageList xs] ↔ sf_valid_port xs := (model xs valid).2
  have exactClause : (clause xs n).holds p ρ ↔ sf_valid_port xs ∧ n = sf_decimal xs (Makoto.Seq.len xs) := by
    simp [clause,resultTy,Term.holdsPick,tagged,Valuation.opened,inside,chosen,
      Term.holdsApp,Term.valApp,port,dec,imageOption,-optionNone,-optionSome]
  rw [exactClause,answer]
  split
  · rename_i yes
    simp [(validIff valid).mp yes,exactDecimal valid (Nat.le_refl _),Makoto.Seq.len,eq_comm]
  · rename_i no
    simp [mt (validIff valid).mpr no]

private def numbers : Term → Option (List Int)
  | .nil => some []
  | .cons (.int x) tail => do return x :: (← numbers tail)
  | _ => none

private def extract : Term → Option (List Int × Int)
  | .pick _ _ _ (.node _ _ (.cons (.int n) _))
      (.bin .and (.app 1 (.cons (.node _ _ vals) _)) _) _ => do return (← numbers vals,n)
  | _ => none

def port (t : Term) : Option Bool := do
  let (xs,n) ← extract t
  guard (t = clause xs n ∧ EchoPortLiteral.between xs 0 255 = true)
  return decide (answer xs = some n)

theorem portIff [m : Meaning] (model : EchoModel.Exact m) (ok : port t = some r) :
    t.holds p ρ ↔ r = true := by
  simp only [port,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Prod.exists,
    Option.some.injEq,Static.guarded] at ok
  obtain ⟨_,_,_,_,⟨rfl,range⟩,rfl⟩ := ok
  rw [clauseIff model (bytes range),decide_eq_true_eq]

def accepts (p : Program) (t : Term) : Bool :=
  (ExampleGoals.Closed.decideTerm p t == some true) ||
    (port t == some true) || (match t with | .not c => port c == some false | _ => false)

theorem valid [m : Meaning] (model : EchoModel.Exact m) (ok : accepts p t = true) :
    t.holds p ρ := by
  simp only [accepts,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with (direct | positive) | negative
  · exact (ExampleGoals.Closed.exactDecision direct).mpr rfl
  · exact (portIff model positive).mpr rfl
  · split at negative <;> try contradiction
    rw [Term.holdsNot,portIff model (beq_iff_eq.mp negative)]
    decide

#print axioms valid
end Makoto.S1.Raw.Full.Goal.EchoExamples
