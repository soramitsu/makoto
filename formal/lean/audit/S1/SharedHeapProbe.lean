import SharedHeapCertified
import SharedHeapProjection

/-! The checked operations act on the decoded allocation, switch, clone,
    move, drops and return. Also release aliases in the other order. -/
open Makoto.S1 Schema Raw Full SharedHeap SharedHeap.Example
set_option autoImplicit false
set_option maxRecDepth 4096

private def failCase {α : Type} (message : String) : IO α :=
  throw (IO.userError message)

private def test (p : Schema.Program) (f : Func) (code : Raw.Block) (n : Int)
    (grant : Bool) : IO Unit := do
  let x := boxed 20 (number n .I64)
  let some store := Calls.prepare p f [x] | failCase "argument"
  let s : SharedHeap.State := ⟨⟨store,41,[30,32,47]⟩,[]⟩
  let oracle : Heap.Oracle := fun i => if i == 41 then grant else !grant
  let some t := walk p f oracle s code | failCase "execution"
  unless t.cells.isEmpty && t.data.next == 42 &&
      t.data.stock == (if grant then [32,47] else [30,32,47]) &&
      t.data.store.retired == (if grant then [30,20] else [20]) &&
      t.data.store.ids.isEmpty && t.data.store.tickets.isEmpty &&
      t.data.store.locals == [empty,empty,empty,empty,empty] &&
      Full.typed p f t.data.store && Full.finish p f t.data.store unit do
    failCase s!"owner accounting {n}/{grant}"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected sharedheap Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := decodeAll bs | failCase "decode"
  let some (f,fid) := p.fns.zipIdx.find? (fun (g,_) =>
    g.name.modName == "main" && g.name.name == "share") | failCase "share"
  unless verify bs fid && !verify (bs ++ [0]) fid do failCase "source"
  let some [first,split,last] := f.body | failCase "entry"
  let code := [first,split,last]
  let some (alloc,clone) := route code | failCase "route"
  let some allocFn := p.fns[alloc]? | failCase "allocation"
  let some cloneFn := p.fns[clone]? | failCase "clone"
  let ns : List Int := [-9223372036854775808,-1,0,41,9223372036854775807]
  for n in ns do
    for grant in [false,true] do test p f code n grant
  let x := boxed 20 (number 11 .I64)
  let init := start x 41 [30]
  let some issued := effect p f abi (fun _ => true) init first.kind | failCase "issue"
  let some (bound,[copy,moveStmt,one,two]) := choose f abi issued split.kind | failCase "arm"
  let some pair := effect p f abi (fun _ => false) bound copy.kind | failCase "alias"
  let some live := effect p f abi (fun _ => true) pair moveStmt.kind | failCase "move"
  let some single := effect p f abi (fun _ => true) live two.kind | failCase "drop original"
  let some gone := effect p f abi (fun _ => true) single one.kind | failCase "drop last"
  unless live.roots == [4,2] && live.data.next == 42 && live.data.stock.isEmpty &&
      single.roots == [4] && single.data.store.retired.isEmpty &&
      gone.cells.isEmpty && gone.data.store.retired == [30,20] do failCase "reverse drops"
  let short := start x 41 []
  let some denied := walk p f (fun _ => false) short code | failCase "empty-stock refusal"
  unless denied.data.store.retired == [20] && denied.data.next == 42 do failCase "retirement"
  let wrong : Func := {f with body := some [first,split,split,last]}
  let controls := [
    Example.check p wrong,
    Example.check p {f with effects := []},
    Example.check {p with fns := p.fns.set alloc {allocFn with ensures := []}} f,
    Example.check {p with fns := p.fns.set clone {cloneFn with ensures := []}} f,
    (Calls.prepare p f [number 0 .I64]).isSome,
    (walk p f (fun _ => true) short code).isSome,
    (effect p f abi (fun _ => true) issued copy.kind).isSome,
    (effect p f abi (fun _ => false) bound
      (.Call (some 2) (.Fn clone) [.Shared ⟨2,[]⟩] [])).isSome,
    (effect p f abi (fun _ => false) bound
      (.Call (some 3) (.Fn clone) [.Mut ⟨2,[]⟩] [])).isSome,
    (effect p f abi (fun _ => false) bound
      (.Call (some 3) (.Fn clone) [.Value (.Copy 2)] [])).isSome,
    (effect p f abi (fun _ => false) pair copy.kind).isSome,
    (effect p f abi (fun _ => false) live moveStmt.kind).isSome,
    (effect p f abi (fun _ => false) single two.kind).isSome,
    (effect p f abi (fun _ => false) gone copy.kind).isSome,
    (effect p f abi (fun _ => false) gone one.kind).isSome]
  for (ok,i) in controls.zipIdx do
    if ok then failCase s!"accepted alteration {i}"
  IO.println s!"shared heap {fid} {ns.length*2} paths reverse drops empty-stock refusal {controls.length} controls trailing byte"
