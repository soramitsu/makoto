import HostMixedReplayCover

/-! Vary the world, host observation, environment responses, declaration
    depth and cursor outside the fixed listener transcript. Keep the same
    tape and compare the derived bounds with independent executions. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo replay " ++ msg))

private def obs : Machine.Obs := fun _ _ => [17]
private def tape (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n < 2 then ⟨-3,List.replicate 8 9⟩ else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let mut exits := 0
  let mut reached := 0
  let mut limits := 0
  for depth in [3,4,13] do
    for fd in [(-4095 : Int),-1,1,9223372036854775807] do
      let w := {Effects.World.finite [some 52] with stdout := [8], history := [.time]}
      let a := {root with budget := ⟨2,depth⟩,fuel := 2,world := w}
      let rs := tape fd
      let some r := Entry.Transcript.capture p (reference a rs 32) | bad s!"record {fd}"
      let n := r.length
      let i := Entry.Transcript.required r
      unless n == (if fd < 0 then 29 else 32) && i == (if fd < 0 then 27 else 29) &&
          r.result.isSome == (fd < 0) && r.log.length == 3 do bad "charge"
      if (Entry.Transcript.capture p (reference a rs (n-1))).isSome then bad "short capture"
      for k in [0,171] do
        let o := fun _ => k != 0
        for (fuel,steps) in [(n-1,i),(n,i-1),(n-1,i-1),(n,i),(n+19,i+17)] do
          let x := budgets {a with next := k} fuel steps
          let z := HostReserve.VC.actual x o rs
          let out := Entry.Dispatch.start p z
          if fuel < n || steps < i then
            let .ordinary (.rejected .limit ..) := out | bad "short run"
            limits := limits + 1
          else if fd < 0 then
            let .ordinary (.success y) := out | bad "exit"
            unless y.value == number 1 .U8 && y.state.ticks == r.ctrl.ticks &&
              y.memory.next == k && y.memory.host.world.stdout == [8] do bad "exit state"
            exits := exits + 1
          else
            let .handoff q := out | bad "handoff"
            unless q.ctrl.ticks == r.ctrl.ticks && q.data.next == k &&
                q.data.stock.length == fuel && q.data.host.world.stdout == [8] do
              bad "handoff state"
            reached := reached + 1
  let changed := {root with fid := p.fns.length}
  if (Entry.Transcript.capture p (reference changed (tape 1) 32)).isSome then bad "entry"
  unless (exits,reached,limits) == (24,24,72) do bad "totals"
  IO.println "Echo replayed 12 reference transcripts over 120 budget and oracle combinations. Checked 24 exits, 24 handoffs, 72 limits, 12 short captures and a changed entry."
