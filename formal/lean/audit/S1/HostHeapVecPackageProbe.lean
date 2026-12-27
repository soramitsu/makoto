import HostHeapVecPackage

/-! Check a package with vector creation, moves, repeated reservations,
    a drop, an ordinary allocation and a scalar return. -/
open Makoto.S1 Schema Raw Full HostBox
open HostReserve.StaticVec
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Obs := fun _ _ => []
private def tape : HostLive.Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (fid steps : Nat) (a b : Bool) : IO Unit := do
  let args := [number 5 .Usize,number 23 .Usize]
  let oracle := fun k : Nat => if k == 0 then a else b
  let input : Request obs :=
    ⟨fid,args,⟨steps,1⟩,steps,oracle,0,tape,Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p input | failCase "vector computation"
  let want := if b then some (if a then 2 else 1) else if a then some 1 else none
  let cap := if b then 23 else if a then 5 else 0
  let result := if fid == 5 then Full.Value.node (.vec want cap) [] else Full.bit b
  let retired := (if a && b then [1] else [])
  let dead := if fid == 5 then retired else want.toList ++ retired
  unless out.value == result && out.memory.host.calls.live.store.retired == dead &&
      out.state.ticks == steps && out.history.length == steps && out.memory.next == 2 do
    failCase "capacity, names or charge"
  let .rejected .limit .. := HostReserve.enter p {input with budget := ⟨steps-1,1⟩}
    | failCase "step limit"
  let .rejected .limit .. := HostReserve.enter p {input with fuel := steps-1}
    | failCase "fuel limit"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected vector package"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := decodeAll bytes | failCase "canonical Core"
  for (i,n) in [(5,5),(6,7),(7,2),(8,1)] do
    let some f := p.fns[i]? | failCase "function"
    let some body := f.body | failCase "body"
    unless Line.bounds p f body == some (1,n) do failCase s!"bounds {i}"
  unless (Line.verify bytes).isSome do failCase "source package"
  for (i,n) in [(5,5),(6,7)] do
    for a in [true,false] do
      for b in [true,false] do trial p i n a b
  let some f := p.fns[5]? | failCase "first body"
  let some [u,v,x,y,z] := f.body | failCase "computation"
  for code in [[v,x,y,z],[u,x,y,z],[u,v,x,y],[u,v,x,y,{x with kind := .Drop ⟨3,[]⟩},z]] do
    let q := {p with fns := p.fns.set 5 {f with body := some code}}
    if Line.accepts q then failCase s!"invalid computation {code.length}"
  if (Line.verify (bytes ++ [10])).isSome then failCase "trailing bytes"
  IO.println "Vector package, 4 bodies, 8 returns, 16 resource cutoffs, 5 rejected mutations"
