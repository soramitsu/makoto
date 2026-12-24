import NestedLoanTyped

/-! The checked source lives in nested_loan/main.mkt. The observer
establishes these instruction and type-table equalities from raw bytes.
`copy = true` adds a checked slice-to-slice byte copy to the helper. -/
namespace Makoto.S1.Loans.Nested.Fixture
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def context (p : Schema.Program) : Option Context := do
  return ⟨p.types,(← p.fns[6]?).locals,(← p.fns[5]?).locals⟩

def u8 : Schema.Ty := .Int .U8
def array : Schema.Ty := .Array u8 6
def leftField : Schema.FieldDef := ⟨"left",.Struct 0⟩
def rightField : Schema.FieldDef := ⟨"right",.Struct 0⟩
def bytesField : Schema.FieldDef := ⟨"bytes",array⟩
def flagField : Schema.FieldDef := ⟨"flag",u8⟩

structure Declared (g : Context) (row pair : Schema.StructDef) : Prop where
  rowTy : g.types[0]? = some (.Struct row)
  pairTy : g.types[1]? = some (.Struct pair)
  rowFields : row.fields = [bytesField,flagField]
  pairFields : pair.fields = [leftField,rightField]
  caller : g.caller.map (·.ty) = [.Struct 1,.Int .Usize,.Int .Usize,.Int .Usize,.Int .Usize,.Int .Usize]
  argA : localTy g.callee 0 = some (.Slice u8)
  argB : localTy g.callee 1 = some u8
  argC : localTy g.callee 2 = some u8
  argD : localTy g.callee 3 = some (.Slice u8)

def plan : Mixed.Plan where
  id := 5
  dst := none
  values := []
  loans := [
    ⟨0,⟨0,[.field 0,.field 0,.range 1 2]⟩,true,true⟩,
    ⟨1,⟨0,[.field 0,.field 0,.index 3]⟩,true,false⟩,
    ⟨2,⟨0,[.field 1,.field 1]⟩,true,false⟩,
    ⟨3,⟨0,[.field 1,.field 0,.range 4 5]⟩,false,true⟩]

def usize (n : Nat) : Operand := .const (.num .usize n)
def byte (n : UInt8) := Value.num .u8 n.toNat

def code (copy : Bool) (high pos : Nat) : Routine where
  caller := 6
  setup := [
    (0,.range ⟨0,[.field 0,.field 0]⟩ (usize 0) (usize high) 1 2),
    (1,.bounds 3 (usize pos) ⟨0,[.field 0,.field 0]⟩),
    (2,.range ⟨0,[.field 1,.field 0]⟩ (usize 0) (usize 2) 4 5)]
  plan := plan
  helper := if copy then [
    (0,.bounds 4 (usize 0) ⟨0,[]⟩),
    (1,.bounds 5 (usize 0) ⟨3,[]⟩),
    (2,.bind 6 (.load ⟨3,[.index 5]⟩)),
    (3,.assign ⟨0,[.index 4]⟩ (.copy 6)),
    (4,.assign ⟨1,[]⟩ (.const (byte 8))),
    (5,.assign ⟨2,[]⟩ (.const (byte 9)))]
  else [(0,.assign ⟨1,[]⟩ (.const (byte 8))),(1,.assign ⟨2,[]⟩ (.const (byte 9)))]

structure Row where
  a : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  e : UInt8
  f : UInt8
  flag : UInt8

def Row.value (x : Row) : Value :=
  .record 0 [.array [byte x.a,byte x.b,byte x.c,byte x.d,byte x.e,byte x.f],byte x.flag]

def input (x y : Row) : Frame
  | 0 => some (.record 1 [x.value,y.value])
  | _ => none

def output (copy : Bool) (x y : Row) : Value :=
  .record 1 [{x with a := if copy then y.a else x.a, c := 8}.value,{y with flag := 9}.value]

def frames (copy : Bool) (x y : Row) :=
  ((code copy 2 2).prepare (input x y)).getD (fun _ => none,fun _ => none)

def returned (copy : Bool) (x y : Row) :=
  (run plan.id (code copy 2 2).helper (frames copy x y).2).getD (fun _ => none)

theorem prepared (copy : Bool) (x y : Row) :
    (code copy 2 2).prepare (input x y) = some (frames copy x y) := by
  cases copy <;> rfl

theorem invoked (copy : Bool) (x y : Row) :
    run plan.id (code copy 2 2).helper (frames copy x y).2 = some (returned copy x y) := by
  cases copy <;> rfl

theorem replies (copy : Bool) (x y : Row) :
    Replies plan.loans (frames copy x y).2 (returned copy x y) := by
  intro l mem
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨.field (.field .range),fun _ => ⟨.array [byte x.a,byte x.b],
      .array [byte (if copy then y.a else x.a),byte x.b],?_,?_,rfl,?_⟩⟩
    · cases copy <;> rfl
    · cases copy <;> rfl
    · intro xs eq; cases eq; exact ⟨_,rfl,rfl⟩
  · refine ⟨.field (.field (.index .here)),fun _ => ⟨byte x.c,byte 8,?_,?_,rfl,?_⟩⟩
    · cases copy <;> rfl
    · cases copy <;> rfl
    · intro _ h; contradiction
  · refine ⟨.field (.field .here),fun _ => ⟨byte y.flag,byte 9,?_,?_,rfl,?_⟩⟩
    · cases copy <;> rfl
    · cases copy <;> rfl
    · intro _ h; contradiction
  · exact ⟨.field (.field .range),fun ex => nomatch ex⟩

theorem executed (copy : Bool) (x y : Row) {gs : List Loan} (perm : plan.loans.Perm gs) :
    ((code copy 2 2).resume (input x y) gs).bind (· 0) = some (output copy x y) := by
  obtain ⟨t,_,orders⟩ := Nested.routine (prepared copy x y) (invoked copy x y) (replies copy x y)
  rw [orders gs perm,← orders plan.loans (.refl _)]
  cases copy <;> rfl

theorem overlap (x y : Row) : (code false 2 1).prepare (input x y) = none := by rfl
theorem pastEnd (x y : Row) : (code false 2 6).prepare (input x y) = none := by rfl
theorem empty (x y : Row) :
    ((code true 0 2).prepare (input x y)).isSome = true ∧
    (code true 0 2).invoke (input x y) = none := by exact ⟨rfl,rfl⟩

end Makoto.S1.Loans.Nested.Fixture
