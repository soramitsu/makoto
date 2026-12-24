import ExecutionRepliesRows

namespace NiuePay.ExecutionWriteArithmetic
open ExecutionOperands ExecutionWrites ExecutionReplies
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def small (n : Int) : Bool := decide (fits n)

def checked (s : Frame) (e : Expr) : Bool :=
  small (eval s false e) &&
  match e with
  | .bin .shl _ y => decide (0 ≤ eval s false y ∧ eval s false y < 64)
  | .bin .div a b => decide (0 ≤ eval s false a ∧ 0 < eval s false b)
  | _ => true

def Narrow (s : Frame) (e : Expr) :=
  checked s e = true ∧ getSigned (eval s true e) = some (eval s false e)

theorem conversion (s : Frame) (e : Expr) (h : checked s e = true) : Narrow s e := by
  refine ⟨h,?_⟩
  have bound := (Bool.and_eq_true _ _ |>.mp h).1
  have ok : fits (eval s false e) := of_decide_eq_true bound
  rw [expression,getSigned,if_pos ok]

def empty : Frame := ⟨0,false,fun _ _ => 0⟩

def Amounts (s : Frame) : Prop :=
  ∀ a b, small (s.reply "second_shift_tuple" [a,b]) = true

theorem supplied_amounts (word : Nat) (passed : Bool) (fp : BitVec 64) :
    Amounts (frame fromC word passed fp 0) := by
  have ok : fromC.shifts.all (fun pair => small pair.2) = true := by decide
  intro a b
  change small (↑(((fromC.shifts[32*a.toNat+b.toNat]?).bind
    (fun p => some p.2)).getD 0)) = true
  generalize h : fromC.shifts[32*a.toNat + b.toNat]? = v
  cases v with
  | none => rfl
  | some val =>
    have mem : val ∈ fromC.shifts := List.mem_of_getElem? h
    exact List.all_eq_true.mp ok val mem

#print axioms conversion
#print axioms supplied_amounts
end NiuePay.ExecutionWriteArithmetic
