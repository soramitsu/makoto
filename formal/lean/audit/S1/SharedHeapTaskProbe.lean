import SharedHeapSpawn

/-! Cross-check the executable table counts against the address table.
    Four references to the same allocation can be released in any
    order. A completed task keeps its handle until a join transfers it. -/
open Makoto.S1 Raw Full SharedHeap
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private abbrev Slots := Tasks.Table (Tasks.Thread (List Nat) (List Nat))
private def ids : Schedule.View (List Nat) (List Nat) := ⟨id,id⟩

private def checkState (s : SharedHeap.State) (a : Slots) (remaining : Nat) : IO Unit := do
  unless ids.count a 71 == remaining && s.refs.count 71 == remaining &&
      s.roots.length == remaining && s.data.next == 19 && s.data.stock == [91,93] &&
      s.data.store.retired == (if remaining == 0 then [71,63] else []) &&
      [63,71,91,93].all (fun i => s.books.count i == 1) &&
      s.books.length == 4 do failCase s!"wrong reference or owner count at {remaining}"

private def orders : List (List Nat) :=
  let slots := [0,1,2,3]
  slots.flatMap fun x => (slots.erase x).flatMap fun y =>
    let remaining := (slots.erase x).erase y
    remaining.map fun z => x::y::z::remaining.erase z

def main : IO Unit := do
  let s : SharedHeap.State := ⟨⟨⟨List.replicate 4 empty,[],[]⟩,19,[91,93]⟩,
    [.active 0 [] ⟨71,boxed 63 (number 31 .I64)⟩]⟩
  let a : Slots := Tasks.Table.empty.push (.live 0 [71])
  checkState s a 1
  let some tmp := alias (fun _ => false) s 0 1 | failCase "clone"
  let some rollback := drop tmp 1 | failCase "denied spawn"
  checkState rollback a 1
  let mut live := s
  let mut tasks := a
  for dst in [1,2,3] do
    let some next := alias (fun _ => false) live 0 dst | failCase "child"
    live := next
    tasks := tasks.push (.live 1 [71])
    checkState live tasks (dst + 1)
  let finished := tasks.put 4 (some (.done 1 [71]))
  checkState live finished 4
  let joined := (finished.put 1 (some (.live 0 [71,71]))).put 4 none
  checkState live joined 4
  unless ids.count (finished.put 4 none) 71 == 3 &&
      ids.count (finished.put 1 (some (.live 0 [71,71]))) 71 == 5 do
    failCase "undetected missing or duplicated capture"
  unless orders.length == 24 && decide orders.Nodup do failCase "permutations"
  for order in orders do
    let mut r := live
    let mut a' := tasks
    let mut n := 4
    for slot in order do
      let some next := drop r slot | failCase "release"
      if (drop next slot).isSome then failCase "double release"
      r := next
      a' := a'.put (slot+1) (some (.done 0 []))
      n := n-1
      checkState r a' n
  IO.println "shared tasks 24 release orders 96 double releases refused rollback finish join and 2 count controls"
