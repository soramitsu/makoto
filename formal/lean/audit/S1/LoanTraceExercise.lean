import LoanTraceSecond

/-! Compare the traced interpreter with Rust for every byte and each positive step. -/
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

private def byte? : Option Value → Option Int
  | some (.scalar (.num .u8 i)) => some i
  | _ => none

private def check (r : Traced.Record) : IO Unit := do
  unless (r.held 1).isNone && (r.entry 0).isSome && r.events.map Inner.view == Inner.pattern &&
      display (r.reply 0) == display (r.returned 1) &&
      display (r.reply 0) == display (r.resumed 1) && (display (r.reply 0)).isSome do
    throw (IO.userError "bad nested trace")

private def verifyStep (r : Traced.Record) (n : Nat) (old : Option Int) : IO Unit := do
  check r
  let some saved := r.outer | throw (IO.userError "missing count frame")
  unless (saved 1).isNone && byte? (saved 2) == some n && byte? (saved 5) == old &&
      (saved 5).isNone == old.isNone && byte? (r.resumed 5) == some (n-1 : Nat) do
    throw (IO.userError "wrong preserved temporary")

def main (args : List String) : IO Unit := do
  let [kind,file] := args | throw (IO.userError "expected fixture and Core path")
  unless kind == "nested" || kind == "count" do throw (IO.userError "fixture")
  let nested := kind == "nested"
  let limit := if nested then 13 else 7
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  for n in [:256] do
    let input := argument n (data n)
    let some r := Traced.run p 9 limit choose input (n+20) | throw (IO.userError "traced evaluation")
    let .ret (some (.scalar (.num .u16 z))) := r.label | throw (IO.userError "count type")
    let layout := none :: (if nested then Traced.marks n n else Traced.stamps n n)
    let cursor := if nested then (if n == 0 then 3 else 5*n+2) else 2*n+3
    unless r.state.history.map (fun e => e.outer.isSome) == layout.map Option.isSome &&
        r.cursor == cursor do
      throw (IO.userError "wrong call placement or schedule")
    let mut i := 1
    for entry in r.state.history do
      if entry.outer.isSome then
        verifyStep entry i (if i == n then none else some i)
        i := i+1
      else check entry
    unless i == n+1 do throw (IO.userError "wrong number of step calls")
    record 9 n z (r.state.frame 1)
  for n in [1:256] do
    let s := retained (setSlot (fun _ => none) 5 (some (.num .u8 (255-n : Nat)))) n (data n)
    let some r := Traced.stepCall p (choose n).val s | throw (IO.userError "step")
    verifyStep r n (some (255-n : Nat))
    let some z := byte? (r.resumed 5) | throw (IO.userError "step type")
    record 10 n z (r.resumed 1)
  unless (Traced.run p 9 (limit-1) choose (argument 1 (data 1)) 16).isNone &&
      (Traced.run p 9 limit choose (argument 1 (data 1)) 1).isNone &&
      (Traced.run p 9 limit choose (argument 0 .unit) 16).isNone &&
      (Traced.run p 9 limit choose (argument 256 (data 0)) 300).isNone &&
      (Traced.stepCall p Sequence.plain (retained (fun _ => none) 0 (data 1))).isNone &&
      (Traced.exitCall p Sequence.plain (fun _ => none)).isNone do
    throw (IO.userError "invalid traced execution accepted")
