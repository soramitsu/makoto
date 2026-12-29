import ValidatorBridgeJoinBranchCases

/-! Use the same Core program for the Lean check and the Rust run.
    This family has only whole Boolean locals. Any projected fact in
    either implementation is unexpected. -/
open Makoto.S1 Schema ValidatorBridge.Flow
open Lean (Json toJson)
open NativeProof.CoreJson
set_option autoImplicit false

private def json : Nat → J → Option Json
  | 0,_ => none
  | n+1,x => do
    match x with
    | .nil => return .null
    | .bool b => return toJson b
    | .nat i => return toJson i
    | .str s => return toJson s
    | .arr xs => return .arr (← xs.mapM (json n)).toArray
    | .obj fields => return .mkObj (← fields.mapM fun (k,v) => do return (k,← json n v))

private def state : Option ValidatorBridge.Flow.Init → Option Json
  | none => some .null
  | some ⟨whole,maybe,[],[],[]⟩ => some (.arr #[toJson whole,toJson maybe])
  | _ => none

private def row (i j k : Nat) : Option Json := do
  let f := Entry.Cases.fn i j k
  let p := Entry.Cases.pkg f
  let some (⟨.If cond yes no,_,_⟩ :: _) := f.body | none
  let (a,b) ← Entry.trace p f cond yes no
  let endAt := fun (out : Raw.Full.Static.Out) =>
    state (out.next.map (ValidatorBridge.Flow.Frame.state ∘ Entry.record))
  return .arr #[← json 128 (Schema.encode p),← endAt a,← endAt b,
    ← state ((Entry.merge a b).map ValidatorBridge.Flow.Frame.state),toJson (Entry.accepts p f)]

def main : IO Unit := do
  for i in [:4] do
    for j in [:4] do
      for k in [:3] do
        let some result := row i j k | throw (IO.userError s!"unrepresentable row {i}/{j}/{k}")
        IO.println result.compress
