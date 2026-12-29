import HostFixedFollows
import DataBytes

/-! Check the model prerequisites on the decoded specification tables.
    For every original function, try each reserved index and the next
    out-of-table index in both direct calls and unused branches. -/
open Makoto.S1 Schema Raw Full Goal HostQuestions
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def program (path : String) : IO Schema.Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  return p

private def inspect (path name : String) (count : Nat) (acyclic : Bool) : IO Unit := do
  let p ← program path
  unless p.package == name && p.specFns.length == count do failCase s!"expected {name} table"
  unless grounded p id == acyclic && Countdown.recognized p && Fixed.closedTable p &&
      Laws.modeled p id && Fixed.modeled p id do failCase s!"unmodeled table {name}"
  let slots := (Fixed.operations.map (Fixed.slot p)) ++ [count + Fixed.operations.length]
  unless slots == List.range' count 7 do failCase s!"reserved indices {name}"
  let mut rejected := 0
  for (f,i) in p.specFns.zipIdx do
    for j in slots do
      let call : Spec := ⟨.Call j [],f.ret,f.span⟩
      let dead : Spec := ⟨.If ⟨.Bool true,.Bool,f.span⟩ f.body call,f.ret,f.span⟩
      for body in [call,dead] do
        let q := {p with specFns := p.specFns.set i {f with body}}
        if Fixed.closedTable q || Fixed.modeled q id || Countdown.recognized q ||
            grounded q id then failCase s!"out-of-table call {name} {i} {j}"
        rejected := rejected + 1
  unless rejected == 14*count do failCase s!"mutation count {name}"
  IO.println s!"{name} {count} spec functions, acyclic {acyclic}, {rejected} rejections"

def main (args : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := args | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 0 true
  inspect files "files" 0 true
  inspect echo "echo" 2 false
  inspect tls "tls" 0 true
  inspect crypto "crypto" 3 true
