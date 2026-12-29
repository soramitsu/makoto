import HostHeapVecExternal

/-! Validate the released reserve fixture with separate names for vector
    storage and elements. Inspect both data and history of the return. -/
open Makoto.S1 Schema Raw Full HostBox
open HostReserve.StaticVec
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []
private def tape : HostLive.Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def vector (id : Option Nat) (cap : Nat) :=
  Full.Value.node (.vec id cap) [.node .some [boxed 70 (number 11 .I64)]]

private def trial (p : Schema.Program) (f : Func) (n : Nat) (yes : Bool) : IO Unit := do
  let args := [vector (some 40) 2,number n .Usize]
  let some s := arguments p f args | failCase "arguments"
  let some c := beginAt machine p 5 | failCase "initial control"
  let budget : Budget := ⟨2,1⟩
  let m := boot f 5 s budget Calls.noInput (Effects.World.finite []) tape 8 [71,72]
  let oracle : Oracle := fun _ => yes
  let .success out := drive machine (HostReserve.engine obs oracle) p f budget 2 c m
    | failCase "external reservation"
  let asked := n > 1 && n + 1 ≤ Heap.limit 8
  let grown := asked && yes
  let wanted := if grown then max 4 (n+1) else 2
  let ident := if grown then 71 else 40
  let result := n ≤ 1 || grown
  let t := out.memory.host.calls.live.store
  unless out.value == Full.bit result && Calls.finish p out.memory.host.calls out.value &&
      t.locals[0]? == some (vector (some ident) wanted) &&
      t.ids == [ident,70] && t.retired == (if grown then [40] else []) &&
      t.every label && out.memory.next == 8 + asked.toNat &&
      out.history.length == 2 && out.choices.length == 2 && out.state.ticks == 2 do
    failCase "external result"

private def nested (p : Schema.Program) (f : Func) : IO Unit := do
  let some d := f.locals[0]? | failCase "vector parameter"
  let nested := {d with ty := .Vec (.Option (.Box (.Vec (.Int .I64))))}
  let g := {f with locals := f.locals.set 0 nested}
  let outer := fun v => Full.Value.node (.vec (some 11) 1) [.node .some [boxed 12 v]]
  let mk := fun x => [outer x,number 0 .Usize]
  let empty := Full.Value.node (.vec none 0) []
  let full := Full.Value.node (.vec (some 13) 1) [number 7 .I64]
  for x in [empty,full] do
    let some s := arguments p g (mk x) | failCase "valid nested vector"
    unless s.every label && (Full.get [0,0,0] (outer x)) == some x do
      failCase "projection"
  for x in [Full.Value.node (.vec none 1) [number 7 .I64],Full.Value.node (.vec (some 13) 0) []] do
    let some s := Calls.prepare p g (mk x) | failCase "expected ordinary entry"
    unless storage s 0 && (arguments p g (mk x)).isNone do failCase "malformed nested name"
  for x in [Full.Value.node (.vec (some 11) 1) [],Full.Value.node (.vec (some 12) 1) []] do
    if (arguments p g (mk x)).isSome then failCase "duplicate name"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected vector Core"
  let some p := decodeAll (← IO.FS.readBinFile path).data.toList | failCase "canonical Core"
  let some f := p.fns[5]? | failCase "grow"
  unless HostReserve.StaticVec.accepts p f do failCase "static entry"
  nested p f
  for n in [0,1,2,7,18446744073709551615] do
    for yes in [true,false] do trial p f n yes
  for x in [vector none 2,Full.Value.node (.vec (some 40) 0) [],vector (some 70) 2] do
    if (arguments p f [x,number 2 .Usize]).isSome then failCase "invalid root"
  IO.println "External vectors, 10 reserve returns, 2 nested projections, 7 invalid inputs rejected"
