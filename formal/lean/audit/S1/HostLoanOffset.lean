import HostLoanPartition

/-! A successful checked addition or subtraction on a machine index
    keeps the exact mathematical offset. A wrapping operation contributes
    no offset fact, even if its two operands are simple copies. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def delta (n : Int) : BinOp → Option Int
  | .Add => some n
  | .Sub => some (-n)
  | _ => none

def offset (src : Sources) (op : BinOp) (a b : Operand) : Option Origin := do
  let .slot i ← source src a | none
  let .literal text ← source src b | none
  let n ← text.toInt?
  return .offset i (← delta n op)

variable {x y z : Value} {n d : Int} {i : Nat} {op : BinOp} {src : Sources}
    {v : Values} {a b : Operand} {text : String}

theorem constantWord (literal : some y = constant (.Int text .Usize))
    (parsed : text.toInt? = some n) : y = number n .Usize := by
  symm
  symm at literal
  simp only [constant,parsed,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at literal
  exact literal.choose_spec.2

theorem calculated (kind : delta n op = some d)
    (ok : Full.binary op x (number n .Usize) = .ok z) :
    ∃ u : Int, x = number u .Usize ∧ 0 ≤ u+d ∧ z = number (u+d) .Usize := by
  cases op <;> try contradiction
  all_goals
    cases kind
    simp only [Full.binary,number,reduceCtorEq,or_self,if_false] at ok
    split at ok <;> try contradiction
    simp only [bindOk,reqOk,decide_eq_true_eq,shifts,Bool.false_eq_true,if_false,ordered,
      pureOk,arith,exactOk] at ok
    obtain ⟨_,types,_,⟨fit,rfl⟩,rfl⟩ := ok
    cases types
    simp only [Fits,Data.signed,Bool.false_eq_true,if_false] at fit
    exact ⟨_,rfl,fit.1,rfl⟩

theorem shifted (left : Known v (source src a) x) (right : Known v (source src b) y)
    (ok : Full.binary op x y = .ok z) : Known v (offset src op a b) z := by
  intro h atH
  simp only [offset,Option.bind_eq_bind,Option.bind_eq_some_iff] at atH
  obtain ⟨_,base,atH⟩ := atH
  split at atH <;> try contradiction
  simp only [Option.bind_eq_some_iff] at atH
  obtain ⟨_,lit,atH⟩ := atH
  split at atH <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atH
  obtain ⟨_,parsed,_,kind,rfl⟩ := atH
  obtain rfl := constantWord (right _ lit) parsed
  obtain ⟨u,rfl,low,rfl⟩ := calculated kind ok
  exact ⟨u,(left _ base).symm,low,rfl⟩

#print axioms constantWord
#print axioms calculated
#print axioms shifted
end Makoto.S1.Raw.Full.Calls.Partition
