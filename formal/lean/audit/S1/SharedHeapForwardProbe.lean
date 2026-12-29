import SharedHeapForward

open Makoto.S1 Tasks Selection Raw.Full.SharedHeap.Schedule Forward
set_option autoImplicit false

private abbrev PoolF := Tasks.Pool Forward.Frame (List Nat)
private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def counts (r : PoolF) (xs : List Nat) : IO Unit := do
  for i in [7,9,13] do
    unless owners.count r.tasks i == xs.count i do failCase "ownership changed"

private def one (r : PoolF) (xs : List Nat) (id : Nat) (grant := false) : IO PoolF := do
  let some t := select machine r id {grant} | failCase "blocked"
  counts t xs
  return t

private def trial (xs : List Nat) (n granted : Nat) : IO Nat := do
  let mut r := startPool 0 (.give n xs)
  counts r xs
  let mut steps := 0
  for i in [:granted] do
    r ← one r xs (i+1) true
    if (select machine r (i+1) {}).isSome then failCase "early join"
    steps := steps+1
  if granted < n then
    r ← one r xs (granted+1)
    steps := steps+1
  for i in [:granted] do
    let child := granted+1-i
    r ← one r xs child
    if (select machine r child {}).isSome then failCase "completed worker ran"
    r ← one r xs (child-1)
    if (r.tasks.read child).isSome || (select machine r child {}).isSome then
      failCase "consumed worker survived"
    steps := steps+2
  let some (.live 0 q) := r.tasks.read 1 | failCase "missing entry"
  let .ret result := machine.dispatch q | failCase "no exit"
  unless xs == result && steps+1 ≤ 3*n+1 && r.tasks.next == granted+2 do
    failCase "wrong result or bound"
  return steps

def main : IO Unit := do
  let mut paths := 0
  let mut steps := 0
  let mut grants := 0
  for xs in [[],[7],[9,7,9,7,7]] do
    for n in [:9] do
      for k in [:n+1] do
        steps := steps + (← trial xs n k)
        paths := paths+1
        grants := grants+k
  IO.println s!"Shared forwarding, {paths} paths, {steps} steps before exit, {grants} transfers and joins"
