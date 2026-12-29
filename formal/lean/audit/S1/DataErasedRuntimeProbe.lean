import DataErasedVerify
import ErasedPrinter

open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false

private def failure {α : Type} (message : String) : IO α :=
  throw (IO.userError message)

private def read (path : String) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def rows (p : Schema.Program) (f : Func) (gs : List Obligation) (i : Nat) : IO Unit := do
  IO.println s!"function {i}"
  for row in erasedRows p f (gs.filter fun g => decide (g.cls ≠ .lemmaLaw)) do IO.println row

private def run (path : String) (ordinary : Bool) : IO (Nat × Nat) := do
  let bs ← read path
  let some (p,f,all) := Erased.verify bs 5 64 | failure "verification"
  let some (_,_,_,gs) := Erased.prepare bs 5 64 | failure "entry"
  let laws := (gs.filter fun g => decide (g.cls = .lemmaLaw)).length
  let shape := ((all.takeWhile Erased.ghost).length,all.length,gs.length,laws)
  unless shape == (if ordinary then (1,4,5,1) else (2,3,9,2)) do failure "wrong obligations"
  if ordinary then rows p f gs 5
  if (Goal.goals p f).isSome || Static.function p f then failure "old checker changed"
  if (Erased.verify bs 6 64).isSome then failure "accepted entry with calls"
  let mut accepted := 0
  let mut short := 0
  for x in ([0,1,2,100,2147483648,4294967295] : List UInt32) do
    let args := Erased.argument x
    let ticks := if ordinary then 4 else 3
    let work := if ordinary && x != 0 then 5 else ticks
    for depth in [:3] do
      for steps in [:6] do
        for fuel in [:7] do
          let enough := decide (0 < depth ∧ ticks ≤ steps ∧ work ≤ fuel)
          match Full.enter p 5 args ⟨steps,depth⟩ fuel with
          | .success out =>
            unless enough && out.value == bit true && out.state.ticks == ticks &&
                out.choices.length == work && out.history.length == work &&
                out.memory.locals[0]? == args.head? do failure "wrong return"
            accepted := accepted+1
          | .rejected .limit _ _ =>
            if enough then failure "unexpected limit"
            short := short+1
          | .rejected _ _ _ => failure "unexpected runtime fault"
  return (accepted,short)

private def digits (path : String) : IO Unit := do
  let bs ← read path
  let some (p,f,code,gs) := Erased.prepare bs 15 64 | failure "amount"
  let laws := (gs.filter fun g => decide (g.cls = .lemmaLaw)).length
  unless f.name.name == "digit_count" && (code.takeWhile Erased.ghost).length == 1 &&
      code.length == 6 && gs.length == 17 && laws == 6 do failure "digit rows"
  rows p f gs 15
  if (Erased.verify bs 15 64).isSome then failure "amount needs separate validity"
  let mut ns : List Nat := [3402823669209384634633746074317682114]
  for i in [:37] do ns := 10^i :: (10^i - 1) :: ns
  for n in ns do
    let count := (toString n).length
    let .success out := Full.enter p 15 [number n .U128] ⟨500,1⟩ 500 | failure "digit execution"
    unless out.value == number count .Usize && out.state.ticks == count*8 &&
        out.history.length == count*12-2 do failure s!"digit result {n}"

def main (paths : List String) : IO Unit := do
  let arms::branch::amount::edits := paths | failure "missing files"
  unless (← run arms false) == (144,612) && (← run branch true) == (52,704) do
    failure "wrong budget totals"
  digits amount
  unless edits.length == 14 do failure "missing edits"
  for path in edits do
    let bs ← read path
    if (Erased.read bs).isNone then failure s!"malformed edit {path}"
    if (Erased.verify bs 5 64).isSome then failure s!"missed edit {path}"
  IO.println "196 returns, 1316 budget limits, 75 digit counts and 14 decoded edits rejected"
