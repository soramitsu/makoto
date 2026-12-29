import DataErasedVarintPublicRoundtrip
open Makoto.S1 Schema Raw Full Goal Erased.Varint.Public
set_option autoImplicit false
set_option maxRecDepth 8192

namespace PublicProbe

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def expected : Nat → Nat → List UInt8
  | 0,_ => []
  | n+1,x => if x < 128 then [x.toUInt8] else (128+x%128).toUInt8 :: expected n (x/128)

private def run (p : Program) (i depth : Nat) (args : List Value) : IO Calls.Good := do
  let .success first := Calls.enter p i args ⟨1000,depth⟩ 1000 | failed s!"call {i}"
  let ticks := first.state.ticks
  let n := first.history.length
  let .success out := Calls.enter p i args ⟨ticks,depth⟩ n | failed s!"tight budget {i}"
  unless (out.history.map (·.saved.length)).max?.getD 0 + 1 == depth &&
      out.history.length == n && out.state.ticks == ticks do failed "usage"
  for (b,fuel) in [(⟨ticks-1,depth⟩,n),(⟨ticks,depth-1⟩,n),(⟨ticks,depth⟩,n-1)] do
    let .rejected .limit _ _ := Calls.enter p i args b fuel | failed s!"limit {i}"
  return out

private def read (p : Program) (xs : List UInt8) (e a : Nat) (c : Bool)
    (v : Except Nat Nat) (pos : Nat) : IO Unit := do
  let out ← run p 8 2 (readArgs xs e a c)
  let want : Value := match v with
    | .ok x => .node (.variant 3 0) [number x .U64]
    | .error reason => .node (.variant 3 1) [.node (.variant 0 reason) []]
  unless out.value == want && slot out.memory.live.store 2 == number pos .Usize &&
      slot out.memory.live.store 0 == Erased.Little.buffer xs do failed s!"read {e} {a} {c} {xs}"

private def pair (p : Program) (x : UInt64) (a tail : Nat) : IO Unit := do
  let data := expected 10 x.toNat
  let end' := a+data.length
  let xs := (List.range (end'+tail)).map fun i => (17+43*i).toUInt8
  let out ← run p 7 1 (putArgs xs a x)
  let ys := xs.take a ++ data ++ xs.drop end'
  unless out.value == number end' .Usize &&
      slot out.memory.live.store 0 == Erased.Little.buffer ys do failed s!"write {x}"
  for mode in [true,false] do
    read p ys (if mode then end' else ys.length) a mode (.ok x.toNat) end'

private def malformed (p : Program) : IO Unit := do
  let cases : List (List UInt8 × Nat × Except Nat Nat) :=
    [([],0,.error 0),([128,0],1,.error 0),(.replicate 10 255,10,.error 0),
      (.replicate 10 128 ++ [0],11,.error 1),(.replicate 9 255 ++ [2],10,.error 1),
      ([128,0],2,.ok 0),([255,0],2,.ok 127),(.replicate 9 128 ++ [0],10,.ok 0)]
  for (data,n,want) in cases do
    let xs := [9] ++ data ++ [17]
    match want with
    | .ok x =>
      read p xs (n+1) 1 true (.error 2) 1
      read p xs (n+1) 1 false (.ok x) (n+1)
    | .error why =>
      for mode in [true,false] do read p xs (n+1) 1 mode (.error why) 1

def test (bs : List UInt8) : IO Unit := do
  let some (p,w,_,r,_) := inspect bs 64 | failed "verification"
  for (f,check) in [(w,writer),(r,reader)] do
    if check p {f with requires := []} || check p {f with ensures := f.ensures.reverse} ||
        check p {f with params := f.params.reverse} || check p {f with ret := .Unit} then
      failed "contract edit"
  let some (TypeDef.Enum d) := p.types[3]? | failed "result type"
  for edit in [{d with variants := d.variants.reverse},{d with payloads := d.payloads.reverse}] do
    if resultType {p with types := p.types.set 3 (.Enum edit)} then failed "result layout"
  for x in [0,127,128,16384,2097152,268435456,34359738368,4398046511104,
      562949953421312,72057594037927936,9223372036854775808,18446744073709551615] do
    for (a,tail) in [(0,0),(1,2),(2,4)] do pair p x a tail
  malformed p

end PublicProbe

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected prost Core")
  PublicProbe.test (← IO.FS.readBinFile path).data.toList
  IO.println ("36 exact writes, 72 matching reads, 3 permissive reads, 13 errors preserving " ++
    "the cursor, 372 limits and 10 contract or result edits rejected")
