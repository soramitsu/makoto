import LoanControlNestedVC

/-! Executable stress test. These are separate VM runs in addition to
the kernel theorems. -/
open Makoto.S1
open Loans.Nested
open Loans.Nested.Borrow
open Loans.Nested.Borrow.Joint
open Loans.Nested.Borrow.Joint.Combined

private def bytes : Value → Option (List Int)
  | .record 0 [.array xs,.scalar (.num .u8 flag)] => do
    let cells ← xs.mapM fun
      | .scalar (.num .u8 v) => some v
      | _ => none
    return cells ++ [flag]
  | _ => none

private def display : Option Value → Option (List Int)
  | some (.array [.record 1 [a,b],.record 1 [c,d]]) => do
    return (← bytes a) ++ (← bytes b) ++ (← bytes c) ++ (← bytes d)
  | _ => none

private def row (n i : Nat) : Fixture.Row :=
  let a := fun j => UInt8.ofNat (n+(i+j)*89)
  ⟨a 0,a 1,a 2,a 3,a 4,a 5,a 6⟩

private def data (n : Nat) := rows (row n 0) (row n 7) (row n 14) (row n 21)

private def record (id n : Nat) (result : Int) (slot : Option Value) : IO Unit := do
  let some before := display (some (data n)) | throw (IO.userError "input layout")
  let some after := display slot | throw (IO.userError "output layout")
  IO.println s!"{[Int.ofNat id, Int.ofNat n,result] ++ before ++ after}"

private def choose (i : Nat) : Structured.Choice :=
  if (i / 2) % 2 == 0 then ⟨Sequence.plain,Sequence.ordinary⟩
  else ⟨fun _ _ ls => ls.reverse,fun _ _ _ => (List.reverse_perm _).symm⟩

private def execute (p : Schema.Program) :
    Nat → Control.Config Frame (List Loop.Op) Value → Option (Control.Done Frame Value)
  | _,.unwind r [] => some r
  | 0,_ => none
  | fuel+1,m => do
    let t ← Control.tick (Structured.machine p) choose m
    execute p fuel t

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected merged Core")
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  let some code := Structured.decode p 9 13 | throw (IO.userError "decode")
  for n in [:256] do
    let input := argument n (data n)
    let some r := execute p (38*n + 45) (.enter code [] input 0) | throw (IO.userError "stack")
    let .ret (some (.scalar (.num .u16 z))) := r.label | throw (IO.userError "count type")
    let some q := Structured.execute p 9 13 choose input (n+20) | throw (IO.userError "eval")
    let .ret (some (.scalar (.num .u16 w))) := q.label | throw (IO.userError "eval type")
    unless r.cursor == (if n == 0 then 3 else 5*n+2) && r.cursor == q.cursor && w == z &&
        display (q.state 1) == display (r.state 1) do throw (IO.userError "machine disagreement")
    record 9 n z (r.state 1)
  for n in [1:256] do
    let s := retained (fun _ => none) n (data n)
    let some r := Structured.invoke p (choose n).val s .step | throw (IO.userError "step")
    let some (.scalar (.num .u8 z)) := r 5 | throw (IO.userError "step type")
    record 10 n z (r 1)
