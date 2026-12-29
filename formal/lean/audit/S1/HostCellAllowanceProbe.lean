import HostCellAllowance

/-! Independent dispatch allowance, original step limit and the explicit
    second budget on the two decoded Echo parent paths. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo allowance " ++ why))

private def endpoint (r : Option Fuel.Ctrl) (ticks site : Nat) : IO Unit := do
  let some q := r | bad s!"missing endpoint {site}"
  unless q.ticks == ticks && q.live.fid == 10 && place machine q.live.stack == site do
    bad s!"wrong endpoint {site}"

private def boundary (f : Nat → Option Fuel.Ctrl) (cost ticks site : Nat) : IO Nat := do
  for fuel in [0,cost-1] do
    if (f fuel).isSome then bad s!"short allowance {fuel}/{cost}"
  for fuel in [cost,cost+1] do
    endpoint (f fuel) ticks site
  return 2

private def trial (p : Schema.Program) (s : Mutex.Chain) (header z : Mutex.Start)
    (yes : Bool) (head tail blocked last : Nat) : IO Nat := do
  let j := Post.selected yes
  let some (stop,final) := Post.validate p z j | bad "cursor validation"
  let some mid := Post.initialPart p j (Accept.back z j) | bad "missing frame"
  let some arrivedNode := Post.extraPart p j mid | bad "lost transition"
  endpoint (some mid.ctrl) 64 blocked
  endpoint (some stop) 64 blocked
  endpoint (some arrivedNode.ctrl) 66 last
  endpoint (some final) 66 last
  unless Fuel.untilCost j == head && Fuel.extraCost j == tail && Fuel.postCost j == head+tail &&
      Fuel.atCost j == 74+head && Fuel.fullCost j == 74+head+tail do bad "expected costs"
  let a ← boundary (fun n => Fuel.replay p n z.ctrl (Fuel.toLimit j)) head 64 blocked
  let b ← boundary (fun n => Fuel.continueAt p Post.longer n stop (Fuel.suffix j)) tail 66 last
  let c ← boundary (fun n => Fuel.post p j n z.ctrl) (head+tail) 66 last
  let d ← boundary (Fuel.capped p grant s header j) (74+head) 64 blocked
  let e ← boundary (Fuel.resumed p grant s header j) (74+head+tail) 66 last
  for ticks in [64,65] do
    if (Fuel.continueAt p {root.budget with steps := ticks} 100 stop (Fuel.suffix j)).isSome then
      bad s!"fuel bypassed tick limit {ticks}"
  let some (q,xs) := Fuel.tape p grant s header | bad "no prefix"
  let first := xs ++ Fuel.toLimit j
  let (.running,t) := Raw.run machine p root.budget q first | bad "control prefix"
  endpoint (some t) 64 blocked
  let (.abort .steps,_) := Raw.run machine p root.budget q (first ++ Fuel.suffix j)
    | bad "original limit"
  let (.running,u) := Raw.run machine p Post.longer t (Fuel.suffix j) | bad "extended suffix"
  endpoint (some u) 66 last
  unless Post.finished j u do bad "wrong final continuation"
  return a+b+c+d+e

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (s,header,_,z,_) := Accept.inspect p | bad "scheduler"
  unless (EchoParent.Launch.inspect p).isSome && Fuel.counted p && z.ctrl.ticks == 62 &&
      root.budget.steps == 64 && Post.longer.steps == 66 do bad "entry"
  let yes ← trial p s header z true 3 5 59 32
  let no ← trial p s header z false 2 3 58 61
  IO.println "Echo parent allowance: grant=3+5 total=77,82 denial=2+3 total=76,79 ticks=64,66"
  IO.println s!"Echo parent refused {yes+no} short allowances and 4 short tick limits."
