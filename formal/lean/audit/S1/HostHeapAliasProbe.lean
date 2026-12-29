import HostHeapAliasPackage

/-! Compare alias lifetime and payload retirement across both branches.
    The mixed fixture exercises all three package routes. -/
open Makoto.S1 Schema Raw Full SharedHeap HostReserve.Shared.Alias
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def interfaces : List Interface :=
  [⟨.Box (.Int .I64),"Box<i64>"⟩,
   ⟨.Vec (.Option (.Box (.Int .I64))),"Vec<Option<Box<i64>>>"⟩]

private def exercise (p : Schema.Program) (fid : Nat) (a : Interface) (x : Full.Value)
    (expected : List (List Nat)) : IO Unit := do
  for grant in [false,true] do
    let path := if grant then expected else [[1],[],[],[]]
    let ticks := path.length-1
    let o : Heap.Oracle := fun i => if i == 41 then grant else !grant
    for depth in [0,1,4] do
      for steps in [0,1,ticks-1,ticks,ticks+3] do
        for fuel in [0,1,ticks,ticks+1,ticks+3] do
          let q : HostReserve.VC.Input :=
            ⟨fid,[x],⟨steps,depth⟩,fuel,41,Effects.World.finite [],Calls.noInput⟩
          let enough := depth > 0 && steps ≥ ticks && fuel > ticks
          match enter p a q o with
          | .rejected .limit .. => if enough then failCase "unexpected cutoff"
          | .rejected .. => failCase "invalid alias"
          | .success out =>
            let id := x.owners.foldr Nat.max 0 + 1
            let fresh := List.range' id fuel
            let paid := if grant then id::x.owners else x.owners
            let some first := out.history.head? | failCase "history"
            let some (.allocated got) := HostReserve.Shared.observed first | failCase "reply"
            unless enough && got == (if grant then some x else none) &&
                out.state.ticks == ticks && out.history.map State.roots == path &&
                out.value == Full.unit && out.memory.cells.isEmpty &&
                out.memory.data.store.retired == paid do
              failCase s!"execution {fid} {grant} {steps} {fuel}"
            for t in out.history do
              let active := grant && !t.roots.isEmpty
              unless t.data.next == 42 && t.data.store.ids.isEmpty &&
                  t.data.stock == (if grant then fresh.tail else fresh) &&
                  t.data.store.retired == (if active then [] else paid) &&
                  t.cells.flatMap Entry.ids == (if active then paid else []) &&
                  t.books.mergeSort == (x.owners ++ fresh).mergeSort do
                failCase s!"lifetime {fid} {grant} {steps} {fuel}"

private def replaceArm (p : Schema.Program) (i : Nat) (f : Func) (r : Body) (arm : Block) :=
  {p with fns := p.fns.set i {f with body := some ({r with arm := arm} : Body).code}}

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected aliascall Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify interfaces bs 3 | failCase "package"
  let x := boxed 57 (number (-(2^63 : Int)) .I64)
  let y := boxed 21 (number (2^63-1) .I64)
  let z : Full.Value := .node .some [x]
  let tests : List (Nat × Full.Value) := [(5,x),
    (6,.node (.vec (some 17) 6) [z,.node .none [],.node .some [y]]),(6,.node (.vec none 0) [])]
  for (i,v) in tests do
    let some f := p.fns[i]? | failCase "table"
    let some (a,r) := HostReserve.Shared.Alias.pick interfaces p f | failCase "missing alias"
    let n := if i == 5 then 2 else 6
    let alt := replaceArm p i f r (r.arm.take n ++ (r.arm.drop n).reverse)
    unless accepts interfaces alt 3 do failCase "reversed drops"
    let roots := [[1],[2],[3,2],[4,2]]
    let opened := if i == 5 then roots else roots ++ [[5,4,2],[6,4,2],[7,6,4,2],[8,6,4,2]]
    let drops := if i == 5 then [[2]] else [[6,4,2],[4,2],[2]]
    let reverse := if i == 5 then [[4]] else [[8,6,4],[8,6],[8]]
    exercise p i a v (opened ++ drops ++ [[],[],[]])
    exercise alt i a v (opened ++ reverse ++ [[],[],[]])
  let defs := p.fns.filter (·.body.isSome)
  unless defs.length == 4 &&
      (defs.filter (fun f => (HostReserve.Shared.Alias.pick interfaces p f).isSome)).length == 2 &&
      (defs.filter (fun f => (HostReserve.Shared.lookup interfaces p f).isSome)).length == 1 do
    failCase "routing"
  if HostReserve.Shared.accepts interfaces p 3 then failCase "previous route"
  for i in [5,6] do
    let some f := p.fns[i]? | failCase "alias"
    let some (_,r) := HostReserve.Shared.Alias.pick interfaces p f | failCase "missing body"
    let clone::move::rest := r.arm | failCase "clone arm"
    let .Call _ (.Fn k) .. := clone.kind | failCase "call"
    let some g := p.fns[k]? | failCase "clone declaration"
    let some h := p.fns[r.callee]? | failCase "allocator declaration"
    let edits := [(i,{f with effects := []}),(i,{f with ensures := h.ensures}),
      (k,{g with ensures := []}),(k,{g with intrinsic := some (.Heap .BoxTryNew)}),
      (k,{g with body := some []}),(r.callee,{h with ensures := []})]
    for (j,edit) in edits do
      if accepts interfaces {p with fns := p.fns.set j edit} 3 then failCase s!"record {i} {j}"
    let call := fun d src => {clone with kind := .Call (some d) (.Fn k) [.Shared ⟨src,[]⟩] []}
    let bad := [r.arm.dropLast,r.arm ++ [clone],r.arm.drop 1,clone::clone::move::rest,
      call 2 2::move::rest,call 3 4::move::rest,call 999 2::move::rest,
      clone::{move with kind := .Let 2 (.Use (.Move 3))}::rest,
      clone::move::{move with kind := .Drop ⟨3,[]⟩}::rest]
    for arm in bad do
      if accepts interfaces (replaceArm p i f r arm) 3 then failCase s!"arm {i}"
  let some f := p.fns[6]? | failCase "collection"
  for bad in [x,.node (.vec (some 57) 1) [z],.node (.vec (some 11) 2) [z,z]] do
    if (Calls.prepare p f [bad]).isSome then failCase "bad ownership"
  if accepts interfaces.tail p 3 || (verify interfaces (bs ++ [0]) 3).isSome then failCase "closure"
  IO.println "Shared aliases, 3 routes, 2 drop orders, 900 budgets and 35 edits rejected"
