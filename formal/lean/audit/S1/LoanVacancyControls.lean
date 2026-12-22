import LoanVacancyRestore

/-! Exercise direct roots, a whole vector lent as a slice, adjacent
windows of one array, a shared slot and an actual consumed move in a
single call. These examples test the concrete adapter and its failures. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy.Samples
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 20000000

def byte := Value.num .u8

def before : Frame
  | 0 => some (byte 2)
  | 1 => some (.vector [byte 3,byte 4] 8)
  | 2 => some (.array [byte 5,byte 6])
  | 3 => some (byte 7)
  | 4 => some (.num .usize 0)
  | 5 => some (.num .usize 1)
  | 6 => some (.num .usize 2)
  | 7 => some (.array [byte 8])
  | 8 => some (.vector [] 2)
  | _ => none

def replies : Frame
  | 0 => some (byte 9)
  | 1 => some (.array [byte 33,byte 44])
  | 2 => some (.array [byte 51])
  | 3 => some (byte 52)
  | 4 => some (byte 7)
  | 5 => some (.array [byte 72])
  | _ => none

def directA : Loan := ⟨0,⟨0,[]⟩,true,false⟩
def slice : Loan := ⟨1,⟨1,[]⟩,true,true⟩
def left : Loan := ⟨2,⟨2,[.range 4 5]⟩,true,true⟩
def right : Loan := ⟨3,⟨2,[.index 5]⟩,true,false⟩
def shared : Loan := ⟨4,⟨3,[]⟩,false,false⟩
def directB : Loan := ⟨5,⟨7,[]⟩,true,false⟩
def plan : Mixed.Plan :=
  ⟨8,none,[(6,.move 8)],[directA,slice,left,right,shared,directB],[]⟩

def run (order : List Loan → List Loan) (out : Frame) : Option Frame := do
  let (base,_) ← Mixed.prepare before plan
  Mixed.finish {plan with loans := order plan.loans} (erase plan.loans base) out .unit

def observes (s : Frame) := (List.range 9).map s

def expected := [some (byte 9),some (Value.vector [byte 33,byte 44] 8),
  some (.array [byte 51,byte 52]),some (byte 7),some (.num .usize 0),some (.num .usize 1),
  some (.num .usize 2),some (.array [byte 72]),none]

theorem suspended :
    (Mixed.prepare before plan).map
        (fun pair => (observes (erase plan.loans pair.1),pair.2 6)) =
      some ([none,before 1,before 2,before 3,before 4,before 5,before 6,none,none],before 8) := by
  rfl

theorem returns :
    (run id replies).map observes = some expected ∧
    (run List.reverse replies).map observes = some expected ∧
    (run (fun _ => [shared,right,directB,slice,directA,left]) replies).map observes = some expected := by
  exact ⟨rfl,rfl,rfl⟩

theorem refusals :
    run id (setSlot replies 5 none) = none ∧
    run id (setSlot replies 1 (some (.array []))) = none ∧
    run id (setSlot replies 2 (some (.array [byte 2,byte 3]))) = none ∧
    Mixed.prepare before {plan with loans := left::plan.loans} = none ∧
    Mixed.prepare before {plan with loans := [left,⟨3,⟨2,[.index 4]⟩,true,false⟩]} = none ∧
    Mixed.prepare before {plan with loans := [left,⟨3,⟨5,[]⟩,true,false⟩]} = none ∧
    Mixed.prepare before {plan with values := [(6,.move 7)]} = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy.Samples
