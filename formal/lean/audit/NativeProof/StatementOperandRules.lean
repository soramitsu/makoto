import Lean.Elab.Term
import audit.NativeProof.StatementOperandSource
import audit.NativeProof.StatementPrinter

namespace NativeProof.StatementOperandRules
open Lean StatementOperandSource

open Elab Term in
/-- `StatementPrinter.term` is private to the shared printer module. This names the same
constant without editing that file: its public name if a later revision exports it, and
otherwise Lean's private-name encoding for the module `audit.NativeProof.StatementPrinter`. -/
local elab "statement_printer_term" : term => do
  let exported := `NativeProof.StatementPrinter.term
  let hidden := Name.mkNum (privateHeader ++ `audit.NativeProof.StatementPrinter) 0 ++ exported
  let env ← getEnv
  if env.contains exported then return mkConst exported
  if env.contains hidden then return mkConst hidden
  throwError "StatementPrinter.term is missing"

/-- The independent raw-syntax term printer of `StatementPrinter`, unchanged. -/
def printerTerm : Nat → Json → StatementPrinter.M StatementPrinter.Output := statement_printer_term

/-- The independent per-constructor classification consumed by the raw printer. -/
def expected (t : Tag) (ty h n empty : Bool) : Bool × Bool :=
  match t with
  | .tVar | .tConst | .tCtor | .tSpecFn => (true, true)
  | .tHole | .tInt | .tNat | .tTrue | .tFalse | .tBTrue | .tBFalse | .tUnit
    | .tStructLit | .tListLit | .tNoneLit => (true, false)
  | .tType => (ty, false)
  | .tApp => (empty && h, false)
  | .tProj => (n, n)
  | .tInfix | .tNot | .tNeg | .tBNot | .tForall | .tExists | .tLet | .tIte | .tDite
    | .tCIte | .tCDite | .tMatch | .tStructUpdate => (false, false)

theorem classifiers_agree (t : Tag) (ty h n empty : Bool) :
    (atomic t ty h n empty, nameLike t ty h n empty) = expected t ty h n empty := by
  cases t <;> rfl

theorem wrapper_agrees (o : StatementPrinter.Output) :
    wrap o.atomic o.nameLike o.text = StatementPrinter.operand o := rfl

-- The alias evaluates the shared printer itself.
example : (printerTerm 1 (.arr #[.str "True"])).run {} = .ok (⟨"True", true, false⟩, {}) := rfl

end NativeProof.StatementOperandRules
