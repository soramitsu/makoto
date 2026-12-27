import HostGateWhole
import HostReadyInputs
/-! Compare draw and main on the original control windows at multiple
    stack budgets. Only the synthetic host stream supplies random bytes. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
private def obs : Machine.Obs := fun _ _ => []
private def take (hit : Bool) (i : Nat) : Host.Reply :=
  if i = 0 then ⟨-22,[173]⟩
  else if !hit || i = 1 then ⟨0,[0]⟩
  else if i = 2 then ⟨0,[251]⟩ else ⟨0,[93]⟩
private def tape (hit : Bool) : Machine.Tape obs := fun i a =>
  let r := take hit i
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def populated : Calls.Oracle := fun i => some ((i+19).toUInt8)

private def trace (p : Schema.Program) (root : Nat) (b : Budget) (c : Config Window)
    (initial : Machine.Memory obs) (out : Full.Answer Window (Machine.Memory obs) Full.Value) :
    IO Unit := do
  let mut z := c
  let mut m := initial
  let mut effects := 0
  let mut tests := 0
  let mut prints := []
  for advice in out.choices, u in out.history do
    unless z.live.fid == m.calls.live.fid && z.saved.map (·.fid) == m.calls.saved.map (·.fid) &&
        m.calls.room + m.calls.saved.length + 1 == b.depth &&
        [0,1,7,255].all (fun i => m.calls.input i == initial.calls.input i) do
      failCase "frame, room or stdin"
    if let .block w :: _ := z.live.stack then
      if let some (stmt,_) := machine.fetch w then
        if Machine.marked p stmt.kind then
          let some (_,a) := Machine.check p m.calls stmt.kind | failCase "unready random call"
          let r := take true effects
          let actual := (m.tape 0 a).val
          let current : Host.Bytes := if effects == 1 then [173] else [0]
          unless z.live.fid == 5 && stmt.site == 2 && a.op == .Random && a.callee == 9 &&
              a.actuals == [.buffer 0 current,.scalar .Usize 1] && a.slot == some 0 && a.dst == 1 &&
              decide (Host.Admitted obs a.call a.initial r) && actual.status == r.status &&
              actual.written == r.written && u.calls.live.store.locals[0]? == some (encode r.written) &&
              u.calls.live.store.locals[1]? == some (number r.status .I64) do
            failCase s!"random call {effects}"
          effects := effects + 1
          if effects == 3 then
            let next := (out.memory.tape 0 a).val
            unless next.status == 0 && next.written == [93] do failCase "sentinel consumed"
        if let .Call none (.Fn j) args gs := stmt.kind then
          let some evt := Calls.printSite p none j args gs | failCase "console site"
          let some (.inl bytes) := evt.event m.calls.live.store | failCase "literal"
          unless z.live.fid == 6 do failCase "wrong console frame"
          prints := prints ++ [(stmt.site,bytes)]
    if z.live.fid == 5 && u.calls.live.fid == 8 then
      unless u.calls.live.store.locals[0]? == some (number (if tests == 0 then 0 else 251) .U8) &&
          u.calls.saved.map (·.fid) == (if root == 5 then [5] else [5,6]) do failCase "selection entry"
      tests := tests + 1
    z := (Raw.step machine p b advice z).state
    m := u
  let expected := if root == 5 then [] else [(2,[110,111,110,122,101,114,111]),(3,[10])]
  unless prints == expected && effects == 3 && tests == 2 && z.ticks == out.state.ticks do
    failCase "missing effect, predicate call or console projection"

private def trial (p : Schema.Program) (i depth : Nat) (input : Calls.Oracle) : IO Unit := do
  let some f := p.fns[i]? | failCase "function"
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p i | failCase "control"
  let initial := fun b hit => Machine.Memory.mk (Calls.boot f i s b input)
    (Effects.World.finite [some 29]) (tape hit)
  let run := fun (steps fuel : Nat) (hit : Bool) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b hit)
  let limit := fun (steps fuel : Nat) (hit : Bool) (site ticks : Nat) => do
    let .rejected .limit j k := run steps fuel hit | failCase "missed limit"
    unless j == site && k == ticks do failCase s!"unexpected limit {j}/{k} at depth {depth}"
  let draw := i == 5
  let (steps,fuel,last) := if draw then (37,52,15) else (45,61,8)
  if depth < (if draw then 2 else 3) then
    let (site,ticks) := if draw then (8,17) else if depth == 1 then (0,1) else (8,18)
    for hit in [true,false] do limit 128 160 hit site ticks
    return
  for extra in [0,20] do
    let b : Budget := ⟨steps+extra,depth⟩
    let .success out := run b.steps (fuel+extra) true | failCase "retry failed"
    let m := out.memory.calls
    let w := out.memory.world
    unless out.value == number (if draw then 251 else 0) .U8 &&
        out.state.ticks == steps && out.history.length == fuel && out.choices.length == fuel &&
        out.state.saved.isEmpty && w.history == List.replicate 3 Effect.rand &&
        w.cursor == 0 && w.input 0 == some 29 && w.stdout.isEmpty && w.stderr.isEmpty &&
        m.live.fid == i && m.saved.isEmpty && m.room + 1 == depth &&
        m.live.store.inventory.isEmpty && (m.live.store.tickets.map (·.dst)) == (if draw then [8,5] else []) && Calls.finish p m out.value &&
        [0,1,7,255].all (fun j => m.input j == input j) do failCase s!"result or final state at depth {depth}"
    trace p i b c (initial b true) out
  limit (steps-1) fuel true last steps
  limit steps (fuel-1) true last (steps-1)
  limit 64 200 false (if draw then 8 else 7) 65
  limit 128 96 false (if draw then 8 else 7) 64

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected gate.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless StaticFlow.GateRun.verify bs && !StaticFlow.GateRun.verify (bs ++ [0]) do failCase "Gate whole certificate"
  let p ← program path
  unless p.package == "gate" && p.entry == some 6 do failCase "wrong package or entry"
  for input in [Calls.noInput,populated] do
    for i in [5,6] do
      let depths : List Nat := if i == 5 then [1,2,3,12] else [1,2,3,4,12]
      for depth in depths do trial p i depth input
  IO.println ("Gate capacity, 24 returns after error and zero, 24 short budgets, " ++
    "24 waiting limits and 12 depth limits with empty and populated stdin")
