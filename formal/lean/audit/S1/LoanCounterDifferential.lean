import LoanCounterTotal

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

private def schedule (i : Nat) : Sequence.Orders :=
  if i % 2 == 0 then Sequence.plain else fun _ _ ls => ls.reverse

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected merged Core")
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  for n in [:256] do
    let some r := Loop.run p schedule (n+1) n (data n) | throw (IO.userError "loop")
    let .scalar (.num .u16 z) := r.value | throw (IO.userError "count type")
    unless r.iterations == n do throw (IO.userError "iterations")
    if n == 0 then
      unless (r.frame 5).isNone && (r.frame 6).isNone do throw (IO.userError "unexpected body")
    else
      let some (.scalar (.num .u8 0)) := r.frame 5 | throw (IO.userError "step slot")
      let some (.scalar (.num .u16 t)) := r.frame 6 | throw (IO.userError "increment slot")
      unless z == t do throw (IO.userError "stale increment")
    record 9 n z (r.frame 1)
  for n in [1:256] do
    let s := retained (fun _ => none) n (data n)
    let some r := suspendedStep p (schedule n) s | throw (IO.userError "step")
    let some (.scalar (.num .u8 z)) := r 5 | throw (IO.userError "step type")
    record 10 n z (r 1)
  unless (Loop.run p schedule 2 2 (data 2)).isNone &&
      (Loop.run p schedule 257 256 (data 0)).isNone &&
      (Loop.run p schedule 1 0 .unit).isNone &&
      (suspendedStep p (schedule 0) (retained (fun _ => none) 0 (data 0))).isNone do
    throw (IO.userError "accepted invalid input")
