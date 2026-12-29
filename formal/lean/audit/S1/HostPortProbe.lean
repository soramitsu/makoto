import HostPortRows
import HostReadyInputs

/-! Exercise one byte check for both callers and their common parser.
    Keep the same number of questions while changing a comparison in
    each body, and require the changed claims to be rejected. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def change (p : Schema.Program) (i offset : Nat) (k : StmtKind) : IO Schema.Program := do
  let some f := p.fns[i]? | failCase "missing function"
  let some body := f.body | failCase "missing body"
  let some item := body[offset]? | failCase "missing statement"
  let g := {f with body := some (body.set offset {item with kind := k})}
  return {p with fns := p.fns.set i g}

private def reject (p : Schema.Program) (i n : Nat) : IO Unit := do
  let some g := p.fns[i]? | failCase "missing changed function"
  let some rows := HostQuestions.goals p g | failCase "failed generation"
  unless rows.length == n && !PortRows.verify p do failCase s!"changed slot {i}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless PortRows.verifyBytes bs do failCase "Echo callers and parser"
  if PortRows.verifyBytes (0::bs) then failCase "noncanonical bytes"
  let some p := WindowRows.decode bs | failCase "missing program"
  for (i,n) in [(8,3),(9,4)] do
    let some code := p.fns[i]?.bind (·.body) | failCase "missing caller"
    if selection p [i] || Ceiling.scan p 96 0 code ||
        Sequence.chain p Sequence.closed code || Sequence.chain p (Sequence.borrow 18) code then
      failCase "omitted parser or insufficient depth"
    let some (Schema.Stmt.mk (.Let d (.Binary .Lt x (.Const (.Int "1" .I64)))) _ _) := code[3]? |
      failCase "lower comparison"
    let q ← change p i 3 (.Let d (.Binary .Lt x (.Const (.Int "-1" .I64))))
    reject q i n
    let some (Schema.Stmt.mk (.Call dst (.Fn 17) args ghosts) _ _) := code[8]? | failCase "call site"
    let wrong ← change p i 8 (.Call dst (.Fn 18) args ghosts)
    if PortRows.verify wrong then failCase "different parser edge"
  let some parser := p.fns[17]?.bind (·.body) | failCase "missing parser"
  let some (Schema.Stmt.mk (.Let dst (.Binary .Eq arg (.Const (.Int "0" .Usize)))) _ _) := parser[1]? |
    failCase "length check"
  let changed ← change p 17 1 (.Let dst (.Binary .Eq arg (.Const (.Int "1" .Usize))))
  reject changed 17 40
  IO.println "Echo 8, 9 and 17, 47 checked rows, 2 selected caller pairs, 3 same-count edits, 2 wrong edges and invalid bytes rejected"
