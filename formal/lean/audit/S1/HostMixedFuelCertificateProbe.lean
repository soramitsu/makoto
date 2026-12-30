import HostMixedFuelCertificate

/-! Use a depth outside the captured startup profile. Compare the
    fuel ceiling with both sides of the two different tick cuts. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (grant emptyObs inputsAt)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo fuel ceiling " ++ msg))

private def request (fd : Int) (n : Nat) : HostBox.Request emptyObs :=
  let a := Coverage.Transcript.Startup.input 0 n 1000
  HostReserve.VC.actual {a with budget := {a.budget with depth := 13}} grant (inputsAt fd)

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  if (EchoLock.decode (bs ++ [0])).isSome || !Coverage.Transcript.Startup.check p then
    bad "source check"
  let .ordinary (.rejected .invalid ..) :=
    Entry.Dispatch.start p {request 1 32 with fid := p.fns.length} | bad "invalid function"
  let mut exits := 0
  let mut reached := 0
  let mut limits := 0
  for fd in [(-2 : Int),1] do
    for n in [2,28,29,31,32,80] do
      let a := request fd n
      for req in Offset.Ceiling.ceiling a :: [2,26,27,28,29,1000].map (Entry.recap a) do
        let m := req.budget.steps
        let event := Entry.Dispatch.start p req
        if fd < 0 && n ≥ 29 && m ≥ 27 then
          let .ordinary (.success reply) := event | bad "listener exit"
          unless reply.value == number 1 .U8 && reply.state.ticks == 27 do bad "status"
          exits := exits + 1
        else if fd ≥ 0 && n ≥ 32 && m > 28 then
          let .handoff q := event | bad "handoff"
          unless q.ctrl.ticks == 28 && q.data.next == 0 do bad "handoff state"
          reached := reached + 1
        else
          let .ordinary (.rejected .limit ..) := event | bad s!"limit at {fd} {n} {m}"
          limits := limits + 1
  unless (exits,reached,limits) == (20,6,58) do bad "totals"
  IO.println "Echo at depth 13 checked 84 entry runs, 20 listener exits, 6 handoffs and 58 limits. Rejected a changed program and a missing function."
