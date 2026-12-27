import HostHeapVecConditions

/-! Exercise the checked entry and both outcomes with every combination
    of short and adequate bounds. Force incorrect return bits to fail. -/
open Makoto.S1 Schema Raw Full HostBox HostReserve
open HostReserve.StaticVec
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Obs := fun _ _ => []

private def vector (id cap : Nat) :=
  Full.Value.node (.vec (some id) cap) [.node .some [boxed 70 (number 11 .I64)]]

private def post : VC.Policy := fun _ _ c s v =>
  let t := s.calls.live.store
  c.ticks == 2 && t.every label && s.next == 9 &&
    ((v == Full.bit false && t.locals[0]? == some (vector 40 2) && t.retired.isEmpty) ||
     (v == Full.bit true && t.locals[0]? == some (vector 71 5) && t.retired == [40]))

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected reserve Core"
  let some p := decodeAll (← IO.FS.readBinFile path).data.toList | failCase "Core"
  let some f := p.fns[5]? | failCase "grow"
  let args := [vector 40 2, number 4 .Usize]
  unless entryCheck p 5 && (arguments p f args).isSome do failCase "checked entry"
  let run := fun steps depth fuel limit test =>
    VC.program p ⟨5,args,⟨steps,depth⟩,fuel,8,Effects.World.finite [],Calls.noInput⟩ obs limit test
  for depth in [1,2] do
    for steps in [0,1,2,5] do
      for fuel in [0,1,2,VC.Bound.threshold ⟨steps,depth⟩] do
        let enough := steps ≥ 2 && fuel ≥ 2
        unless run steps depth fuel true post && run steps depth fuel false post == enough do
          failCase "bounds"
  for bit in [true,false] do
    if run 2 1 2 false (fun _ _ _ _ v => v == Full.bit bit) then failCase "missing outcome"
  if run 2 0 2 true post || entryCheck p 6 || entryCheck p 100 then failCase "entry mismatch"
  let some [x,y] := f.body | failCase "helper body"
  let bad := { f with body := some [x,{y with kind := ret 1}] }
  if entryCheck {p with fns := p.fns.set 5 bad} 5 then failCase "return mismatch"
  IO.println "Vector contract, 32 budget combinations, 2 incorrect posts and 4 entry controls rejected"
