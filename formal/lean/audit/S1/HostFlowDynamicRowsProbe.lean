import HostFlowDynamicRows

/-! Check the byte selections on Windows releases, then add unused
    allocation declarations in memory. Compare Gate's predicate in
    both machines at normal, faulting and exhausted entries. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def exercise (p : Schema.Program) (x next : Nat) (grant : Bool)
    (steps fuel : Nat) (fault : Bool) : IO Unit := do
  let some (f,c,s) := Machine.VC.initial p 8 [number x .U8] | failCase "predicate entry"
  let b : Budget := ⟨steps,1⟩
  let m : Machine.Memory obs := ⟨Calls.boot f 8 s b,Effects.World.finite [],tape⟩
  let stock := [91,92,93]
  let host := drive machine (Machine.engine obs) p f b fuel c m
  let mixed := drive machine (HostReserve.engine obs (fun _ => grant)) p f b fuel c
    (HostReserve.Bridge.add next stock m)
  let enough := steps ≥ 2 && fuel ≥ 2
  match host,mixed with
  | .rejected .limit i n,.rejected .limit j t =>
    if fault || enough || i != j || n != t then failCase "budget mismatch"
  | .rejected .unreachable i n,.rejected .unreachable j t =>
    unless fault && i == j && n == t do failCase "fault mismatch"
  | .success r,.success z =>
    unless !fault && enough && r.value == bit (x != 0) && r.value == z.value &&
        r.state.ticks == 2 && z.state.ticks == 2 && z.memory.next == next &&
        z.memory.stock == stock && r.history.length == 2 && z.history.length == 2 &&
        z.history.all (fun h => h.next == next && h.stock == stock) &&
        r.history.map (fun h => h.calls.live.store.locals) ==
          z.history.map (fun h => h.host.calls.live.store.locals) do
      failCase "predicate value, history or resource mismatch"
  | _,_ => failCase "unexpected outcome"

private def checkGate (p : Schema.Program) (slots : List Nat) (target : Nat) : IO Unit := do
  let some f := p.fns[8]? | failCase "Gate predicate"
  let some (s::_) := f.body | failCase "Gate predicate body"
  let broken := {f with body := some [{s with kind := .Unreachable}]}
  let q := {p with fns := p.fns.set 8 broken}
  unless selection q slots && HostReserve.Bridge.declarations q do failCase "fault test"
  let some main := p.fns[6]? | failCase "Gate main"
  let some (call::tail) := main.body | failCase "Gate call"
  let active := {main with body := some ({call with kind := .Call (some 0) (.Fn target) [] []}::tail)}
  if selection {p with fns := p.fns.set 6 active} slots then failCase "allocator call"
  for next in [0,23] do
    for grant in [false,true] do
      for x in List.range 256 do
        exercise p x next grant 2 2 false
      exercise p 1 next grant 1 2 false
      exercise p 1 next grant 2 1 false
      exercise q 1 next grant 2 2 true

def main (args : List String) : IO Unit := do
  let [dir] := args | failCase "expected Windows Core directory"
  let mut selected := 0
  let mut whole := 0
  for name in ["codec","divrem","fill","ledger","mask","octet","pair","search",
      "transfer","workspace","files","gate","crypto","tls","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,slots) := Dynamic.inspect bs false | failCase s!"{name} selection"
    let some f := p.fns[0]? | failCase s!"{name} declaration"
    let full := (Dynamic.inspect bs true).isSome
    unless p.package == name && full == (slots == Dynamic.slotsOf p) do failCase "coverage"
    selected := selected + slots.length
    if full then whole := whole + 1
    for op in [HeapOp.BoxTryNew,.VecTryReserve] do
      let decl := {f with intrinsic := some (.Heap op),body := none}
      let q := {p with fns := p.fns ++ [decl]}
      unless HostReserve.Bridge.declarations q && !HostReserve.Bridge.absent q &&
          selection q slots && Dynamic.candidates q == slots &&
          (slots == Dynamic.slotsOf q) == full do failCase s!"{name} unused declaration"
      let bad := {p with fns := p.fns ++ [{decl with body := some []}]}
      if HostReserve.Bridge.declarations bad then failCase s!"{name} body on allocator"
      if name == "gate" then checkGate q slots p.fns.length
  unless selected == 68 && whole == 11 do failCase "selection totals"
  IO.println "Checked 68 selected bodies in 15 packages, 11 complete. Added 30 unused declarations."
  IO.println "Gate matched 2048 returns, 16 limits and 8 faults. Refused 30 allocator bodies and 2 calls."
