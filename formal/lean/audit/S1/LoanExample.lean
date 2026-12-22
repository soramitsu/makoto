import LoanCore

/-! Five loans, two roots, arbitrary input payloads. The helper reads a
shared slice and writes both mutable slices and both indexed elements. -/

namespace Makoto.S1.Loans.Regions.Core.Example

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def usize (n : Nat) : Operand := .const (.num .usize n)
private def byte (n : Int) := Value.num .u8 n

def plan : Mixed.Plan where
  id := 5
  dst := none
  values := []
  loans := [
    ⟨0,⟨0,[.range 2 3]⟩,true,true⟩,
    ⟨1,⟨1,[.range 4 5]⟩,true,true⟩,
    ⟨2,⟨0,[.index 6]⟩,true,false⟩,
    ⟨3,⟨1,[.index 7]⟩,true,false⟩,
    ⟨4,⟨0,[.range 8 9]⟩,false,true⟩]

def sample (stop pos : Nat) : Routine where
  caller := 6
  setup := [
    (0,.range ⟨0,[]⟩ (usize 0) (usize stop) 2 3),
    (1,.range ⟨1,[]⟩ (usize 2) (usize 4) 4 5),
    (2,.bounds 6 (usize 2) ⟨0,[]⟩),
    (3,.bounds 7 (usize pos) ⟨1,[]⟩),
    (4,.range ⟨0,[]⟩ (usize 3) (usize 5) 8 9)]
  plan := plan
  helper := [
    (0,.bounds 5 (usize 0) ⟨0,[]⟩),
    (1,.bounds 6 (usize 0) ⟨4,[]⟩),
    (2,.bind 7 (.load ⟨4,[.index 6]⟩)),
    (3,.assign ⟨0,[.index 5]⟩ (.copy 7)),
    (4,.bounds 8 (usize 0) ⟨1,[]⟩),
    (5,.assign ⟨1,[.index 8]⟩ (.const (byte 8))),
    (6,.assign ⟨2,[]⟩ (.const (byte 9))),
    (7,.assign ⟨3,[]⟩ (.const (byte 10)))]

structure Six where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def Six.data (x : Six) := [byte x.a,byte x.b,byte x.c,byte x.d,byte x.e,byte x.f]

/-- None selects another fixed array. For vectors the capacity is the
    six current elements plus any number of spare slots. -/
structure Buffer extends Six where
  spare : Option Nat

def storage (data : List Value) : Option Nat → Value
  | none => .array data
  | some n => .vector data (n + 6)

def signature (p : Schema.Program) (vector : Bool) : Prop :=
  ∃ f : Schema.Func, p.fns[6]? = some f ∧
    f.params = [⟨0,.RefMut⟩,⟨1,.RefMut⟩] ∧
    f.locals.map (·.ty) = [.Array (.Int .U8) 6,
      if vector then .Vec (.Int .U8) else .Array (.Int .U8) 6] ++
      List.replicate 8 (.Int .Usize)

def input (x : Six) (y : Buffer) : Frame
  | 0 => some (.array x.data)
  | 1 => some (storage y.data y.spare)
  | _ => none

def output (x : Six) (y : Buffer) : Value × Value :=
  (.array [byte x.d,byte x.b,byte 9,byte x.d,byte x.e,byte x.f],
   storage [byte y.a,byte y.b,byte 8,byte y.d,byte y.e,byte 10] y.spare)

def roots (done : Option Frame) : Option (Value × Value) := do
  let t ← done
  return (← t 0,← t 1)

private def frames (x : Six) (y : Buffer) :=
  ((sample 2 5).prepare (input x y)).getD (fun _ => none,fun _ => none)

private def reply (x : Six) (y : Buffer) :=
  (run plan.id (sample 2 5).helper (frames x y).2).getD (fun _ => none)

theorem prepared (x : Six) (y : Buffer) :
    (sample 2 5).prepare (input x y) = some (frames x y) := by
  rcases y with ⟨data,_ | n⟩ <;> rfl

theorem returned (x : Six) (y : Buffer) :
    run plan.id (sample 2 5).helper (frames x y).2 = some (reply x y) := by
  rcases y with ⟨data,_ | n⟩ <;> rfl

theorem replies (x : Six) (y : Buffer) :
    Replies plan.loans (frames x y).2 (reply x y) := by
  intro l mem ex
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases y with ⟨data,_ | n⟩
  all_goals
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.array [byte x.d,byte x.b],rfl,rfl,
        [byte x.a,byte x.b],[byte x.d,byte x.b],rfl,rfl,rfl⟩
    · exact ⟨.array [byte 8,byte data.d],rfl,rfl,
        [byte data.c,byte data.d],[byte 8,byte data.d],rfl,rfl,rfl⟩
    · exact ⟨byte 9,rfl,rfl,rfl⟩
    · exact ⟨byte 10,rfl,rfl,rfl⟩
    · contradiction

theorem restored (x : Six) (y : Buffer) {gs : List Loan} (perm : plan.loans.Perm gs) :
    roots ((sample 2 5).resume (input x y) gs) = some (output x y) := by
  rw [Routine.agrees (prepared x y) (returned x y) (replies x y) perm]
  rcases y with ⟨data,_ | n⟩ <;> rfl

theorem overlap (x : Six) (y : Buffer) : (sample 2 3).prepare (input x y) = none := by
  rcases y with ⟨data,_ | n⟩ <;> rfl

theorem empty (x : Six) (y : Buffer) :
    ((sample 0 5).prepare (input x y)).isSome = true ∧
    (sample 0 5).invoke (input x y) = none := by
  rcases y with ⟨data,_ | n⟩ <;> exact ⟨rfl,rfl⟩

end Makoto.S1.Loans.Regions.Core.Example
