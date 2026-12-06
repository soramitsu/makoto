import audit.NativeProof.StatementPrinter
import audit.NativeProof.StatementCarrierSource

namespace NativeProof.StatementCarriers
open Lean StatementCarrierSource StatementPrinter

def raw : Ty → Json
  | .unit => .arr #[.str "Unit"]
  | .bool => .arr #[.str "Bool"]
  | .int => .arr #[.str "Int"]
  | .prop => .arr #[.str "Prop"]
  | .list e => .arr #[.str "List", raw e]
  | .option e => .arr #[.str "Option", raw e]
  | .named module name => .arr #[.str "Named", .str module, .str name]

def height : Ty → Nat
  | .list e | .option e => height e + 1
  | _ => 1

/-- The independent raw-syntax printer agrees with the extracted Rust append
operations for every carrier, including nested type applications and names. -/
theorem carrier_agrees (e : Ty) (fuel : Nat) (enough : height e ≤ fuel) (s : State) :
    (carrier fuel (raw e)).run s = .ok (⟨render e,atomic e,false⟩,s) := by
  induction e generalizing fuel with
  | unit | int | prop | bool | named =>
    cases fuel <;> first | contradiction | rfl
  | list e ih | option e ih =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel =>
      have inner := ih fuel (Nat.le_of_succ_le_succ enough)
      change ((carrier fuel (raw e)).run s >>= _) = _
      rw [inner]
      simp only [Except.bind,Bind.bind]
      congr 2

theorem operator_agrees (op : Operator) : symbol (operatorTag op) = some (operator op) := by
  cases op <;> rfl

end NativeProof.StatementCarriers
