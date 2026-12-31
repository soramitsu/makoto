import HostPayloadCost
import HostPayloadRelease

/-! Follow both launch outcomes and check every handoff. Refuse a
    callback without a certificate, a six-step deadline, and a changed
    result. Deleting a nonempty cell or a worker result must be visible. -/
open Makoto.S1 Tasks Tasks.Selection Raw.Full.SharedHeap.Schedule.Payload
open Transfer
set_option autoImplicit false
set_option maxRecDepth 8192

private abbrev Jobs := Pool Frame (List Nat)
private def bad {α : Type} (s : String) : IO α := throw (IO.userError s)

private def turn (a : Jobs) (who : Nat) (c : Choice (List Nat) := {}) : IO Jobs := do
  let some b := select machine a who c | bad s!"stuck at task {who}"
  pure b

private def check (a : Jobs) (jobs cell : List Nat) : IO Unit := do
  for i in [17,23,39] do
    unless owners.count a.tasks i == jobs.count i &&
        count read a.cells i == cell.count i &&
        total owners read a i == (jobs ++ cell).count i do bad "incorrect handle count"

private def handoff (xs ys : List Nat) (grant : Bool) : IO Unit := do
  let a : Jobs := start 0 (.publish xs ys)
  check a (xs ++ ys) []
  let b ← turn a 1
  check b ys xs
  unless readCell b 1 .mutex 2 == some xs do bad "publish"
  if let x::_ := xs then
    let omitCell := {b with cells := b.cells.put 1 none}
    unless total owners read omitCell x < total owners read b x do bad "missing cell"
  let c ← turn b 1 {grant}
  check c ys xs
  let who := if grant then 2 else 1
  unless (select machine c who {}).isNone do bad "missing lock answer"
  if grant && (select machine c 1 {}).isSome then bad "joined running worker"
  let d ← turn c who {lock := some (fun _ => false,ys,xs)}
  check d xs ys
  unless readCell d 1 .mutex 2 == some ys do bad "exchange"
  let e ← if grant then do
    let w ← turn d 2
    check w xs ys
    unless resultAt w 2 1 == some xs do bad "worker result"
    if let x::_ := xs then
      let lost := {w with tasks := w.tasks.put 2 none}
      unless total owners read lost x < total owners read w x do bad "lost result"
    turn w 1
  else pure d
  check e xs ys
  unless (e.tasks.read 2).isNone do bad "remaining worker"
  let f ← turn e 1
  check f (xs ++ ys) []
  unless (f.cells.read 1).isNone do bad "leftover cell"
  let some (.live 0 (.done v)) := f.tasks.read 1 | bad "no return"
  unless v == xs ++ ys do bad "changed order"

def main : IO Unit := do
  let cases : List (List Nat) := [[],[17],[23,17],[17,17,23]]
  for xs in cases do
    for ys in cases do
      handoff xs ys true
      handoff xs ys false
      unless ask xs ys 7 (· == xs ++ ys) == some true &&
          ask xs ys 6 (fun _ => true) == some false &&
          ask xs ys 7 (· == 39 :: (xs ++ ys)) == some false &&
          (Terminal.Search.judge machine Terminal.Search.closed (fun _ => true) 7
            (Transfer.first xs ys)).isNone do bad "verdict"
  IO.println "Checked 32 exchanges, 16 sharp bounds, 16 wrong returns and 16 missing reply tables."
