import LoanMachineCore

/-! Slot-level semantics for the mixed calls. For each iteration install
the live left operand, the exclusive parameter binding and a fresh call
temporary in slots 2, 1 and 5 respectively. Other scalar slots are
arbitrary. The function step invokes dispatch before its subtraction. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture Example
open Sequence.Demo (atIndex)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 9000000

def rows (x y u v : Row) := Value.array [payload x y,payload u v]
def written (x y u v : Row) := rows x y (Dispatch.postLeft y u) (Dispatch.postRight y v)
def bindArray (s : Frame) (a : Value) := setSlot s 1 (some a)
def actual (s : Frame) (n : Int) (a : Value) :=
  setSlot (setSlot (bindArray s a) 2 (some (.num .u8 n))) 5 none
def argument (n : Int) (a : Value) :=
  bindArray (setSlot (fun _ => none) 0 (some (.num .u8 n))) a

def fire (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let (base,entered) ← Mixed.prepare s dispatch
  let out ← Sequence.simulate (atIndex 1) order 4 dispatch.id entered
  Mixed.finish dispatch base out .unit

def decrement (s : Frame) : Option Value := do
  let some (.scalar (.num .u8 n)) := s 0 | none
  guard ((CoreVC.Scalar.num .U8).fits n ∧ 0 < n)
  return .num .u8 (n-1)

/-- Perform both actual preparations, including the copy, and both
restorations in caller order. The scalar result is computed after the
nested dispatch and written to the destination declared by the caller. -/
def call (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let (base,entry) ← Mixed.prepare s loopCall
  let out ← fire order entry
  let value ← decrement out
  Mixed.finish loopCall base out value

theorem staged (s : Frame) (n : Int) (x y u v : Row) :
    Mixed.prepare (actual s n (rows x y u v)) loopCall =
      some (actual s n (rows x y u v),argument n (rows x y u v)) := by rfl

theorem offered (s : Frame) (x y u v : Row) :
    Mixed.prepare (bindArray s (rows x y u v)) dispatch =
      some (bindArray s (rows x y u v),outerInput x y u v) := by
  have shape : setSlot (fun _ => none) 0 (some (rows x y u v)) = outerInput x y u v := by
    funext i
    cases i <;> rfl
  rw [←shape]
  rfl

theorem resumed (s out : Frame) (x y u v : Row) (got : out 0 = some (written x y u v)) :
    Mixed.finish dispatch s out .unit = some (bindArray s (written x y u v)) := by
  have read : readSlot out 0 = some (written x y u v) := by
    simp only [readSlot,got,bind,Option.bind_some]
    rfl
  have back : restore out dispatch.loans s = some (bindArray s (written x y u v)) := by
    simp only [dispatch,restore,got,if_true,bind,Option.bind_some]
    rfl
  have ready : Mixed.returned dispatch out = true := by simp [Mixed.returned,dispatch,read]
  simp [Mixed.finish,ready,guard,back,Mixed.result,show dispatch.dst = none by rfl]

theorem fired (s : Frame) (x y u v : Row) {order : Sequence.Orders} (ok : Sequence.Allowed order) :
    fire order (bindArray s (rows x y u v)) = some (bindArray (bindArray s (rows x y u v))
      (written x y u v)) := by
  obtain ⟨out,_,got,_,all⟩ := Sequence.Demo.output x y u v
  have ran : Sequence.simulate (atIndex 1) order 4 dispatch.id (outerInput x y u v) =
      some out := all order ok
  simp only [fire,offered,bind,Option.bind_some,ran]
  exact resumed _ _ x y u v got

theorem executed (s : Frame) (x y u v : Row) {n : Int} (dom : 0 < n ∧ n ≤ 255)
    {order : Sequence.Orders} (ok : Sequence.Allowed order) :
    call order (actual s n (rows x y u v)) =
      some (setSlot (bindArray (actual s n (rows x y u v)) (written x y u v))
        5 (some (.num .u8 (n-1)))) := by
  have fits : (CoreVC.Scalar.num .U8).fits n := by
    change 0 ≤ n ∧ n ≤ 255
    omega
  let start := setSlot (fun _ => none) 0 (some (.num .u8 n))
  let result := bindArray (argument n (rows x y u v)) (written x y u v)
  have ran : fire order (argument n (rows x y u v)) = some result := fired start _ _ _ _ ok
  have sub : decrement result = some (.num .u8 (n-1)) := by
    have seen : result 0 = some (.num .u8 n) := rfl
    simp [decrement,seen,Value.num,guard,fits,dom.1]
  simp only [call,staged,ran,sub,bind,Option.bind_some]
  rfl

#print axioms fired
#print axioms executed
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
