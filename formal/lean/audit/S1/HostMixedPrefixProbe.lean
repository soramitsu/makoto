import HostMixedPrefixCases

/-! Force a nested parse at each possible environment read on the actual
    Echo entry. Vary the search cap, call depth and allocation answers.
    A deeper call can finish parsing and reach the listener. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo prefix " ++ msg))

private def obs : Machine.Obs := fun _ _ => [17]
private def tape (which : Nat) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply :=
    if n == which then ⟨4,[55,48,48,55,9,9,9,9]⟩
    else if n < 2 then ⟨-3,List.replicate 8 9⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let mut terminal := 0
  let mut short := 0
  let mut exits := 0
  let mut starts := 0
  let w := {Effects.World.finite [some 52] with stdout := [8], history := [.time]}
  for which in [0,1] do
    for fd in [(-4095 : Int),1] do
      let rs := tape which fd
      for depth in [2,3] do
        let a := {root with budget := ⟨2,depth⟩,fuel := 2,world := w}
        let z := reference a rs 32
        if (Entry.Transcript.capture p z).isSome then bad "expected missing recording"
        unless Front.inspect p (reference a rs 12) = .bounded do bad "early cutoff"
        if depth == 2 then
          unless Front.inspect p z = .terminal do bad "nested call"
        else
          unless Front.inspect p z = .bounded do bad "deeper parse"
          unless Front.inspect p (reference a rs 512) = .unknown do bad "unexpected limit"
        for k in [0,171] do
          let o := fun _ => k != 0
          for (fuel,steps) in [(0,512),(12,71),(32,13),(32,100),(512,512)] do
            let x := budgets {a with next := k} fuel steps
            let req := HostReserve.VC.actual x o rs
            let out := Entry.Dispatch.start p req
            if fuel ≤ 32 then
              let .ordinary (.rejected .limit ..) := out | bad "short run"
              short := short + 1
            else if depth == 2 then
              let .ordinary (.rejected .limit 12 ticks) := out | bad "terminal run"
              unless (which == 0 && ticks == 12) || (which == 1 && ticks > 12) do
                bad "nested call site"
              terminal := terminal + 1
            else if fd < 0 then
              let .ordinary (.success _) := out | bad "missing return"
              exits := exits + 1
            else
              let .handoff _ := out | bad "missing handoff"
              starts := starts + 1
  let z := reference {root with budget := ⟨2,2⟩} (tape 0 1) 32
  unless Front.inspect {p with fns := p.fns.take 10} z = .unknown do bad "truncated program"
  unless Front.inspect p {z with args := [number 1 .U8]} = .unknown do bad "malformed arguments"
  unless (terminal,short,exits,starts) == (8,64,4,4) do bad "totals"
  IO.println "Echo prefix checked 8 nested depth limits, 64 short runs, 4 returns, 4 handoffs and 2 malformed inputs."
