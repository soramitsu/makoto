import HostTypedHeightOracle

/-! Exercise both ceilings at once. The recursive example needs more
    frames with each call. The leaf uses depth zero in the control
    interpreter because its entry frame is already present. -/
open Makoto.S1 Schema Cooperative Network Typed.Charge
set_option autoImplicit false
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)
private def codes : Codes Nat := ⟨0,1,2⟩
private def answers (mode i : Nat) : Network.Answer Nat :=
  ⟨{condition := mode == 1 || (mode == 2 && i % 3 == 0)},mode != 0,1,i,0,Nat.add⟩

private def status : Network.Terminal Nat → Nat × Nat × Option Raw.Trap
  | .live => (0,0,none)
  | .returned v => (1,v,none)
  | .fault e => (2,0,some e)
  | .invalid => (3,0,none)
  | .deadlock => (4,0,none)

private def summary {C : Type} (s : Network.System C Nat) :=
  let x := s.pool
  (status x.stop,x.current.id,x.spent,x.seed,x.next,x.locks,x.now,x.log.length)

private def exercise (p : Program) (mode n : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let seed := BitVec.ofNat 64 17
  let xs := Stream.history (answers mode) n
  let first := Height.target Raw.source p codes 10 seed xs
  let second := Height.target Raw.machine p codes 10 seed xs
  unless first.1 == second.1 && summary first.2 == summary second.2 do fail "reference disagreement"
  let b := Height.least first
  let mut shallow := 0
  let mut short := 0
  let mut paid := 0
  for steps in [0,b.steps-1,b.steps,b.steps+1] do
    for depth in [0,1,b.depth-1,b.depth,b.depth+1] do
      let u := run Raw.source p ⟨steps,depth⟩ codes (Network.initial Raw.source p 10 seed) xs
      let v := run Raw.machine p ⟨steps,depth⟩ codes (Network.initial Raw.machine p 10 seed) xs
      unless summary u == summary v do fail "execution disagreement"
      let stack := status u.pool.stop == status (.fault .depth)
      let clock := status u.pool.stop == status (.fault .steps)
      let ok := !stack && !clock
      if ok != (decide (b.depth ≤ depth ∧ b.steps ≤ steps)) then fail "threshold"
      if ok != (summary u == summary first.2) then fail "final state"
      if stack then shallow := shallow+1
      if clock then short := short+1
      if ok then paid := paid+1
  return (b.depth,shallow,short,paid)

def main (args : List String) : IO Unit := do
  let [root] := args | fail "inputs"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / "echo.json")).data.toList
  let some p := Registry.check bs 64 10 | fail "Echo"
  let some f := p.fns[10]? | fail "entry"
  let some g := p.fns[14]? | fail "worker"
  let stmt := fun (i : Nat) (kind : StmtKind) => (⟨kind,i,⟨0,i,i+1⟩⟩ : Stmt)
  let ret := stmt 90 (.Return none)
  let call := stmt 91 (.Call none (.Fn 14) [] [])
  let fork := stmt 92 (.Spawn 0 14 [])
  let edit := fun body work =>
    {p with fns := (p.fns.set 10 {f with body := some body}).set 14 {g with body := some work}}
  let mut shallow := 0
  let mut short := 0
  let mut paid := 0
  for (q,i) in [p,edit [ret] [ret],edit [call,ret] [ret],
      edit [call,ret] [call,ret],edit [fork,ret] [call,ret]].zipIdx do
    for mode in [:3] do
      for n in [0,1,2,5,16] do
        let (d,x,y,z) ← exercise q mode n
        if i == 1 && d != 0 then fail "leaf"
        if i == 2 && n > 0 && d != 2 then fail "two frames"
        if i == 3 && n > 0 && d != n+1 then fail "recursion"
        shallow := shallow+x
        short := short+y
        paid := paid+z
  unless shallow + short + paid == 1500 && shallow > 0 && short > 0 && paid > 0 do fail "coverage"
  IO.println s!"1500 budget pairs on both cursors. {shallow} depth limits, {short} step limits, {paid} funded."
