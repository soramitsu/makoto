import BorrowCore
import NestedLoanFixture

/-! Common projection of the five captured programs. The generated
audit checks each template by reduction from the full Core bytes. -/
namespace Makoto.S1.Loans.Nested.Borrow.Example
open Fixture

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def rows : Schema.StructDef :=
  ⟨⟨"main","Row"⟩,[bytesField,flagField],false,false,none,⟨0,0,48⟩⟩
def pairs : Schema.StructDef :=
  ⟨⟨"main","Pair"⟩,[leftField,rightField],false,false,none,⟨0,50,96⟩⟩
def types : Table := [.Struct rows,.Struct pairs]

def param (i : Nat) (exclusive : Bool) : Loan := ⟨i,⟨i,[]⟩,exclusive,false⟩

def helper (copy : Bool) : Proc :=
  ⟨([.Slice u8,u8,u8,.Slice u8] ++
      (if copy then [.Int .Usize,.Int .Usize,u8] else [])).map slot,
    [param 0 true,param 1 true,param 2 true,param 3 false],[0,1,2,3],
    if copy then [0,3] else [],(code copy 2 2).helper,none⟩

def caller (high pos : Nat) : Proc :=
  ⟨([Schema.Ty.Struct 1] ++ List.replicate 5 (Schema.Ty.Int .Usize)).map slot,
    [param 0 true],[0],[],(code false high pos).setup,some (3,plan)⟩

def main : Proc := ⟨[],[],[],[],[],none⟩

def model (copy : Bool) (high pos : Nat) : Graph :=
  ⟨types,[none,none,none,none,none,some (helper copy),some (caller high pos),some main],some 7⟩

def world (copy : Bool) : World := (model copy 2 2).world id

theorem callOK (copy : Bool) (x y : Row) :
    pass (world copy) 7 6 (input x y) = true := by cases copy <;> rfl

theorem overlap (x y : Row) :
    pass ((model false 2 1).world id) 7 6 (input x y) = false := by rfl

theorem pastEnd (x y : Row) :
    pass ((model false 2 6).world id) 7 6 (input x y) = false := by rfl

theorem empty (x y : Row) :
    pass ((model true 0 2).world id) 7 6 (input x y) = false := by rfl

theorem tooShort (x y : Row) :
    pass (world true) 1 6 (input x y) = false := by rfl

theorem badRank (x y : Row) :
    pass ((model true 2 2).world (fun _ => 1)) 7 6 (input x y) = false := by rfl

end Makoto.S1.Loans.Nested.Borrow.Example
