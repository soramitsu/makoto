import HostHeapOnce

/- Check every allocation path for each supplied input. The negative
   contracts missing exactly one required outcome at a time. -/
open Makoto.S1 Schema Raw Full HostReserve.VC
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def target (p : Schema.Program) (name : String) : IO (Func × Nat) := do
  let some pair := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == "main" && f.name.name == name)
    | failCase s!"missing {name}"
  return pair

private def observe : HostBox.Obs := fun _ _ => []
private def request (id : Nat) (args : List Full.Value) : Input :=
  ⟨id,args,⟨30,2⟩,32,9,Effects.World.finite [],Calls.noInput⟩

private def anyResult : HostReserve.VC.Policy := fun _ _ _ _ _ => true

private def nested (n : Int) (missing : Option (Bool × Bool) := none) (fuel := 32) : HostReserve.VC.Policy := fun _ _ c s v =>
  c.saved.isEmpty && s.calls.saved.isEmpty && s.calls.room == 1 && s.next == 11 &&
  s.world.history.isEmpty && s.calls.live.store.ids.isEmpty &&
  [true,false].any fun one => [true,false].any fun two =>
    let inner := if one then Value.node .some [boxed 1 (number n .I64)] else Value.node .none []
    let outer := if two then Value.node .some [boxed (1+one.toNat) inner] else Value.node .none []
    let count := one.toNat + two.toNat
    missing != some (one,two) && v == outer &&
      s.stock == List.range' (1+count) (fuel-count) &&
      s.calls.live.store.retired == (if one && !two then [1] else [])

private def payload := Value.node (.vec (some 40) 2) [.node .some [boxed 70 (number 11 .I64)]]

private def vector (n : Nat) (missing : Option Bool := none) (fuel := 32) : HostReserve.VC.Policy := fun _ _ c s v =>
  let asked := n == 2 || n == 7
  s.next == 9 + asked.toNat && s.world.history.isEmpty && c.saved.isEmpty && s.calls.saved.isEmpty &&
  [true,false].any fun grew =>
    let storage := if grew then 71 else 40
    let capacity := if grew then (if n == 2 then 4 else 8) else 2
    let expected := Value.node (.vec (some storage) capacity) payload.children
    (!grew || asked) && missing != some grew && v == bit (n ≤ 1 || grew) &&
      s.stock == List.range' (71+grew.toNat) (fuel-grew.toNat) &&
      s.calls.live.store.locals[0]? == some expected &&
      s.calls.live.store.ids == [storage,70] &&
      s.calls.live.store.retired == (if grew then [40] else [])

private def sweep (bs : List UInt8) (p : Schema.Program) (a : Input)
    (policy : Nat → HostReserve.VC.Policy) : IO Unit := do
  let n := Bound.threshold a.budget
  unless n == 304 && Bound.once bs {a with fuel := 0} observe false (policy 0) do
    failCase "single check failed"
  for fuel in [0,1,n-1,n,n+1,2*n] do
    let request := Bound.atFuel a fuel
    unless program p request observe true (policy fuel) do failCase s!"safety failed at {fuel}"
    if fuel ≥ n && !program p request observe false (policy fuel) then failCase s!"return lost at {fuel}"
  if Bound.once bs a observe false (fun _ _ _ s _ => !s.stock.isEmpty) then
    failCase "postcondition saw unused names"

def main (args : List String) : IO Unit := do
  let [boxes,reserve] := args | failCase "expected nested box and vector Core"
  let bs := (← IO.FS.readBinFile boxes).data.toList
  let some p := decodeAll bs | failCase "box Core required"
  let (_,i) ← target p "nest"
  let (callee,j) ← target p "wrap"
  for n in [(-9223372036854775808 : Int),-1,0,41,9223372036854775807] do
    let a := request i [number n .I64]
    unless verify bs a observe false (nested n) do failCase s!"missing nested result {n}"
    sweep bs p a (fun fuel => nested n none fuel)
    for first in [true,false] do
      for second in [true,false] do
        let absent := some (first,second)
        if program p a observe false (nested n absent) ||
            Bound.once bs a observe false (nested n absent 0) then
          failCase s!"missed nested case {n}/{first}/{second}"
  let trial := request i [number 41 .I64]
  for a in [{trial with fuel := 0},{trial with fuel := 2},{trial with budget := ⟨1,2⟩},
      {trial with budget := ⟨30,1⟩}] do
    unless program p a observe true anyResult && !program p a observe false anyResult do
      failCase "wrong limit policy"
  for b in [Raw.Budget.mk 1 2,⟨30,1⟩] do
    let a := {trial with budget := b}
    unless Bound.once bs a observe true anyResult && !Bound.once bs a observe false anyResult do
      failCase "control bound overrode step or depth budget"
  let bad := {p with fns := p.fns.set j {callee with effects := []}}
  for limit in [true,false] do
    if program bad trial observe limit anyResult ||
        program p {trial with args := [bit false]} observe limit anyResult ||
        program p {trial with budget := ⟨30,0⟩} observe limit anyResult ||
        verify (bs ++ [0]) trial observe limit anyResult then failCase "accepted bad input"
  let vs := (← IO.FS.readBinFile reserve).data.toList
  let some q := decodeAll vs | failCase "vector Core required"
  let (_,grow) ← target q "grow"
  for n in [(0 : Nat),1,2,7,18446744073709551615] do
    let a := request grow [payload,number n .Usize]
    unless verify vs a observe false (vector n) do failCase s!"missing vector result {n}"
    sweep vs q a (fun fuel => vector n none fuel)
    for grew in (if n == 2 || n == 7 then [true,false] else [false]) do
      if program q a observe false (vector n (some grew)) ||
          Bound.once vs a observe false (vector n (some grew) 0) then failCase s!"missed vector case {n}/{grew}"
  let (_,run) ← target q "run"
  for limit in [true,false] do
    if program q (request run [number 2 .Usize]) observe limit anyResult ||
        Bound.once vs (request run [number 2 .Usize]) observe limit anyResult then
      failCase "reached clock without a host proof"
  IO.println "5 nested and 5 vector checks, 27 false postconditions, 4 budget pairs and 10 refusals passed"
  IO.println "10 single checks, 60 safety and 30 return replays, 37 false policies, 2 budget pairs and 2 host refusals passed"
