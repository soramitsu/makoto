import LoanControlCount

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
    let t ← Control.tick (Structured.model p) choose m
    execute p fuel t

private def st (k : Schema.StmtKind) : Schema.Stmt := ⟨k,0,⟨0,0,0⟩⟩

private def nested (p : Schema.Program) : IO Unit := do
  let test := st (.Let 4 (.Binary .Gt (.Copy 2) (.Const (.Int "0" .U8))))
  let br := st (.If (.Copy 4) [st (.Break 1)] [st (.Continue 0)])
  let loop := fun body => st (.While [test] (.Copy 4) [] [] body false)
  let init := retained (fun _ => none) 2 (data 1)
  let dec := st (.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] [])
  let copy := st (.Assign ⟨2,[]⟩ (.Copy 5))
  let ret := st (.Return (some (.Copy 2)))
  let trials := [([loop [loop [br]],ret],2),([loop [loop [ret]],dec,ret],2),
      ([loop [dec,copy,loop [st (.Continue 1)],ret],ret],0),
      ([loop [dec,copy,st (.Continue 0),ret],ret],0),
      ([loop [loop [st (.Break 0)],dec,copy],ret],0),
      ([loop [dec,copy],st (.If (.Copy 4) [dec] [ret])],0)]
  for (body,expected) in trials do
    let some tree := Structured.read 32 0 body | throw (IO.userError "nested read")
    let some r := execute p 256 (.enter tree [] init 0) | throw (IO.userError "nested stack")
    let .ret (some (.scalar (.num .u8 n))) := r.label | throw (IO.userError "nested return")
    let some q := Control.eval (Structured.model p) choose 128 tree init 0 |
      throw (IO.userError "nested evaluator")
    let .ret (some (.scalar (.num .u8 m))) := q.label | throw (IO.userError "nested value")
    unless n == expected && m == n && q.cursor == r.cursor && display (q.state 1) == display (r.state 1)
      do throw (IO.userError "nested result")
  for bad in [[st (.Break 0)],[st (.Continue 0)],[loop [st (.Break 1)]],
      [loop [loop [st (.Continue 2)]]],[st (.While [st (.Break 0)] (.Copy 4) [] [] [] false)],
      [st (.Return (some (.Move 2)))],[st .Unreachable],[st (.Drop ⟨2,[]⟩)]] do
    unless (Structured.read 32 0 bad).isNone do throw (IO.userError "invalid statement")
  let some forever := Structured.read 32 0 [loop [st (.Continue 0)]] |
    throw (IO.userError "infinite loop")
  unless (execute p 128 (.enter forever [] init 0)).isNone &&
      (execute p 64 (.enter (.branch 2 .skip .skip) [] init 0)).isNone &&
      (execute p 64 (.enter (.stop (some 6)) [] init 0)).isNone &&
      (Structured.decode p 9 6).isNone do throw (IO.userError "invalid execution")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected merged Core")
  let some tree := CoreVC.Native.Verify.parse 256 (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  nested p
  let some code := Structured.decode p 9 7 | throw (IO.userError "decode")
  for n in [:256] do
    let input := argument n (data n)
    let some r := execute p (16*n + 32) (.enter code [] input 0) | throw (IO.userError "stack")
    let .ret (some (.scalar (.num .u16 z))) := r.label | throw (IO.userError "count type")
    let some q := Structured.run p 9 7 choose input (n+10) | throw (IO.userError "eval")
    let .ret (some (.scalar (.num .u16 w))) := q.label | throw (IO.userError "eval type")
    unless r.cursor == 2*n+3 && r.cursor == q.cursor && w == z &&
        display (q.state 1) == display (r.state 1) do throw (IO.userError "machine disagreement")
    record 9 n z (r.state 1)
  for n in [1:256] do
    let s := retained (fun _ => none) n (data n)
    let some r := suspendedStep p (choose n).val s | throw (IO.userError "step")
    let some (.scalar (.num .u8 z)) := r 5 | throw (IO.userError "step type")
    record 10 n z (r 1)
