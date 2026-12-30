import HostMixedShutdownPassageFast
import HostTaskRoundWorkerCut

/-! The tape has two remaining sockets after the first grant.
    Refusing the next fork consumes the close reply and exposes
    an extra error. Check that a missing final socket is detected
    even on the branch that the all-grant replay would skip. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo listener turn bound " ++ msg))

private def tape (changed : Bool) : Machine.Tape emptyObs := fun i site =>
  let xs := (if i == 0 then "" else "3").toUTF8.data.toList
  let reply : Host.Reply := if i < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    else if i == 2 then ⟨1,[]⟩
    else if site.call.op == .netClose then ⟨0,[]⟩
    else if i == 4 || i == 7 || (changed && i == 8) then ⟨-1,[]⟩
    else ⟨Int.ofNat (i+100),[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def worker : Budget := ⟨107,4⟩

private def advance (p : Schema.Program) (m : Mutex.Machine) (j : Signal.Joint)
    (schedule : List Bool) : IO Signal.Joint := do
  let mut u := j
  for grant in schedule do
    let some successor := Shutdown.Joint.step p 3 57 20 worker m u 0 (.select 1 grant)
      | bad "stopped"
    u := successor
  return u

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  for changed in [false,true] do
    let a := HostReserve.VC.actual (budgets root 92 75) grant (tape changed)
    let some (p,q,_) := Signal.check bs a 57 20 worker a.budget [] | bad "handoff"
    unless Shutdown.Joint.Passage.checked p worker 20 do bad "source"
    if Shutdown.Joint.Passage.checked p worker 13 || Shutdown.Joint.Passage.checked p ⟨0,4⟩ 20 then bad "short budget"
    let m := PoolCounter.installed p a 3 57 20 worker a.budget grant
    let go := advance p m
    let ready ← go (Signal.fresh q) (List.replicate 8 false ++ [true,false])
    let some (.live 10 v) := ready.pool.tasks.read 1 | bad "parent"
    unless Again.atPC v == 32 && (store v).locals[5]? == some (number 1 .I64) &&
        (store v).locals[22]? == some (number 1 .U64) do bad "header"
    let remaining := v.data.host.tape
    if Shutdown.Joint.Passage.enough 1 3 3 1 remaining || Shutdown.Joint.Passage.enough 1 0 4 1 remaining then bad "short horizon"
    if Shutdown.Joint.Passage.enough 1 3 4 1 remaining == changed then bad "missing socket"
    unless Shutdown.Joint.Passage.enough 1 3 5 1 remaining do bad "later recovery"
    let check := Shutdown.Joint.Passage.fast 1
    for polls in [:8] do
      unless check 3 polls 1 remaining == Shutdown.Joint.Passage.sufficient 1 3 polls 1 remaining do
        bad "tape scan mismatch"
    unless check 3 5 1 remaining && !(check 0 5 1 remaining) &&
        !(check (2^64) 5 (2^64) remaining) do bad "capacity bounds"
    if check 3 4 1 remaining == changed then bad "count of failed replies"
    let faults := if changed then 3 else 2
    let horizon := 4096
    let target := horizon + 1 - faults
    unless check target horizon 1 remaining && !(check (target+1) horizon 1 remaining) do
      bad "large horizon"
    for yes in [false,true] do
      let branch := if yes then [false,true,false] else List.replicate 5 false
      let retries := if yes then 0 else if changed then 2 else 1
      let suffix := [false] ++ branch ++ List.replicate retries false ++ branch ++ [false]
      let done ← go ready suffix
      let some (.live 10 w) := done.pool.tasks.read 1 | bad "final parent"
      unless Again.atPC w == 68 && (store w).locals[22]? == some (number 3 .U64) &&
          suffix.length ≤ 5 * (if changed then 5 else 4) + 1 do bad "final loop"
  IO.println "Checked two Echo tapes, both grant and refusal, retry horizons, a 4096-poll bound and arrival at 68."
