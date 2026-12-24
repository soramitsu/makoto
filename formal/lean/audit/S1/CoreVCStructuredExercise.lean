import CoreVCStructuredReceipt
import CoreVCNativeKernel

/-! Interpreter exercises of the actual release bytes. All expectations
are checked only after the independent receipt checker returns true. -/
open Makoto.S1.CoreVC.Native
open Makoto.S1.CoreVC.Calls.Mixed (dispatch direct execute)
open Makoto.S1.Bridge (initial)

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def expected : String → Option (List (Option Int) × List Int × Nat)
  | "Branch" => some ([some 9,some 8,some 1,some 8,none],[9],5)
  | "First" => some ([some 9,some 8,some 1,some 8,none],[9],6)
  | "Else" => some ([some 0,some 0,some 0,none,some 0],[1],5)
  | "Loop" => some ([some 0,some 0,some 0],[9,8,7,6,5,4,3,2,1],5)
  | "Join" => some ([some 9,some 9,some 1,some 8,some 8],[9],5)
  | "Math" => some ([some 8,some 8,some 9],[9],5)
  | _ => none

def main (args : List String) : IO Unit := do
  let key :: dir :: names := args | throw (IO.userError "expected case, release directory and proof names")
  let some (values,inputs,index) := expected key | throw (IO.userError "unknown example")
  let root := System.FilePath.mk dir
  let prelude ← octets (root / "Prelude.lean")
  let core ← octets (root / "core.json")
  let ledger ← octets (root / "arith.ofuda")
  let files ← names.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let check := Structured.Replay.check Example.kernel
  let pkg : Published.Package := ⟨core,ledger,files⟩
  let (k,payload)::(_,other)::rest := files | throw (IO.userError "expected two receipts")
  unless check prelude pkg && check prelude {pkg with files := files.reverse} do
    throw (IO.userError "original release refused")
  let text := String.ofList (core.map fun b => Char.ofNat b.toNat)
  let before := if key == "Else" then "\"value\":\"0\"" else "\"value\":\"9\""
  let changed := (text.replace before "\"value\":\"8\"").toUTF8.data.toList
  if changed == core then throw (IO.userError "empty mutation")
  let some alternate := Verify.parse 256 changed | throw (IO.userError "invalid alternate JSON")
  let some program := Makoto.S1.Schema.decode alternate | throw (IO.userError "invalid alternate Core")
  unless (Structured.regenerate program).isSome do throw (IO.userError "alternate outside fragment")
  let edits : List Published.Package := [
    {pkg with files := files.tail},
    {pkg with files := files ++ [(k,payload)]},
    {pkg with files := (k,other) :: files.tail},
    {pkg with files := (k,payload ++ [0]) :: files.tail},
    {pkg with files := (k,payload) :: (k,other) :: rest},
    {pkg with core := core ++ [0]},
    {pkg with core := changed},
    {pkg with ofuda := ledger.drop 1}]
  for edit in edits do
    if check prelude edit then throw (IO.userError "accepted changed release")
  if check (prelude ++ [0]) pkg then throw (IO.userError "accepted changed Prelude")
  let some tree := Verify.parse 256 core | throw (IO.userError "invalid JSON")
  let some p := Makoto.S1.Schema.decode tree | throw (IO.userError "invalid Core")
  let some i := p.entry | throw (IO.userError "entry missing")
  let some f := p.fns[i]? | throw (IO.userError "entry index")
  let some raw := f.body | throw (IO.userError "entry body")
  for run in [dispatch p 32 12,direct p 32 12] do
    let some t := execute run f 12 32 raw.dropLast (initial []) | throw (IO.userError "no result")
    let some (u,es) := Structured.record run f 12 32 raw.dropLast (initial []) |
      throw (IO.userError "no trace")
    let ids := List.range f.locals.length
    unless ids.map t == values && ids.map u == values do throw (IO.userError "unexpected caller frame")
    let observed := es.map fun e => (e.target,e.args,e.value,e.frame 0)
    let calls := inputs.map fun x => (index,[x],x-1,some x)
    unless observed == calls do throw (IO.userError "unexpected trace")
  let noun := if inputs.length == 1 then "call" else "calls"
  IO.println s!"{key} accepted two orders and rejected nine changes. Both interpreters matched {inputs.length} {noun}."
