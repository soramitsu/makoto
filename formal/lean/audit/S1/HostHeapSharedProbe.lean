import HostHeapSharedContract

/-! Compare the two package routes on typed, ownership-bearing inputs.
    The unextended mixed engine must reject each shared constructor. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []
private def interfaces : List Interface :=
  [⟨.Box (.Int .I64),"Box<i64>"⟩,⟨.Option (.Box (.Int .I64)),"Option<Box<i64>>"⟩,
   ⟨.Box (.Box (.Int .I64)),"Box<Box<i64>>"⟩,
   ⟨.Vec (.Option (.Box (.Int .I64))),"Vec<Option<Box<i64>>>"⟩]

private def exercise (p : Schema.Program) (fid : Nat) (a : Interface) (x : Full.Value) : IO Unit := do
  for grant in [false,true] do
    let o : Heap.Oracle := fun i => if i == 41 then grant else !grant
    let input : HostReserve.VC.Input := ⟨fid,[x],⟨3,1⟩,3,41,Effects.World.finite [],Calls.noInput⟩
    let ordinary := HostReserve.VC.actual input o
      (fun _ s => Host.fallback obs s.call s.initial : HostLive.Machine.Tape obs)
    let .rejected .invalid 0 1 := HostReserve.enter p ordinary | failCase "ordinary boundary"
    for depth in [1,4] do
      for steps in [0,1,2,3,7] do
        for fuel in [0,1,2,3,7] do
          let q := {input with budget := ⟨steps,depth⟩,fuel := fuel}
          match enter p a q o with
          | .rejected .limit .. => if steps ≥ 3 && fuel ≥ 3 then failCase "unexpected cutoff"
          | .rejected .. => failCase "invalid wrapper"
          | .success out =>
            let id := x.owners.foldr Nat.max 0 + 1
            let fresh := List.range' id fuel
            let expected := if grant then id::x.owners else x.owners
            let [during,paid,done] := out.history | failCase "history"
            let some (.allocated got) := observed during | failCase "reply"
            unless got == (if grant then some x else none) && (observed paid).isNone &&
                steps ≥ 3 && fuel ≥ 3 && out.state.ticks == 3 && out.memory.data.next == 42 &&
                out.value == Full.unit && during.roots == [1] && during.data.store.ids.isEmpty &&
                during.data.store.retired == (if grant then [] else x.owners) &&
                during.cells.flatMap Entry.ids == (if grant then expected else []) &&
                during.books.mergeSort == (x.owners ++ fresh).mergeSort &&
                paid.cells.isEmpty && paid.data.store.retired == expected && done.cells.isEmpty &&
                out.memory.data.store.retired == expected &&
                out.memory.data.stock == (if grant then fresh.tail else fresh) do
              failCase s!"retirement {fid} {grant} {steps} {fuel}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected sharecall Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify interfaces bs 3 | failCase "package"
  let x := boxed 57 (number (-(2^63 : Int)) .I64)
  let y := boxed 21 (number (2^63-1) .I64)
  let z : Full.Value := .node .some [x]
  let tests : List (Nat × Full.Value) := [(5,x),(6,z),(6,.node .none []),(7,boxed 37 y),
    (8,.node (.vec (some 17) 6) [z,.node .none [],.node .some [y]]),(8,.node (.vec none 0) [])]
  for (i,v) in tests do
    let some f := p.fns[i]? | failCase "table"
    let some a := lookup interfaces p f | failCase "missing wrapper"
    exercise p i a v
  let defs := p.fns.filter (·.body.isSome)
  unless defs.length == 7 && (defs.filter (fun f => (lookup interfaces p f).isSome)).length == 4 do
    failCase "routing"
  for grant in [false,true] do
    let input : HostBox.Request obs := ⟨10,[number 8 .I64],⟨4,2⟩,4,fun _ => grant,41,
      (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
    let .success out := HostReserve.enter p input | failCase "ordinary caller"
    unless out.state.ticks == 4 && out.memory.next == 42 &&
        out.value.owners == (if grant then [1] else []) do failCase "ordinary ownership"
  for i in [5,6,7,8] do
    let some f := p.fns[i]? | failCase "wrapper"
    let some [first,drop,ret] := f.body | failCase "wrapper body"
    let some r := route [first,drop,ret] | failCase "route"
    let some g := p.fns[r.callee]? | failCase "declaration"
    let edits := [(i,{f with effects := []}),(i,{f with body := some [first,ret]}),
      (i,{f with body := some [drop,first,ret]}),(i,{f with ensures := g.ensures}),
      (r.callee,{g with ensures := []}),(r.callee,{g with intrinsic := some (.Heap .BoxTryNew)}),
      (r.callee,{g with body := some []})]
    for (j,edit) in edits do
      if accepts interfaces {p with fns := p.fns.set j edit} 3 then failCase s!"mutation {i} {j}"
  let some f := p.fns[8]? | failCase "collection"
  for bad in [x,.node (.vec (some 57) 1) [z],.node (.vec (some 11) 2) [z,z]] do
    if (Calls.prepare p f [bad]).isSome then failCase "bad ownership"
  if accepts interfaces.tail p 3 || (verify interfaces (bs ++ [0]) 3).isSome then failCase "closure"
  IO.println "Shared wrappers, 4 payload types, 600 budgets, 12 ordinary refusals, 2 ordinary returns and 33 edits rejected"
