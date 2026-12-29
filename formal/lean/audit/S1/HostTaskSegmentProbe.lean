import HostTaskSegmentInterval
import HostTaskRoundWorkerCut

/-! Enumerate the entire interval after one launch, then truncate
    after two worker turns with two live siblings. Check the real
    mutex payment, the atomic increment and the cut before return. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Listener
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo interval " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if site.call.op == .accept then Growth.input.tape i site
  else if i == 5 && site.call.op == .recv then Rounds.oneByte 4 site
  else Rounds.oneByte i site

private def atTick (t : Mutex.Table) (i n : Nat) : Bool :=
  match t.tasks.read i with
  | some (.live tag w) => tag == (if i == 1 then 10 else 14) && w.ctrl.ticks == n
  | _ => false

private def cells (t : Mutex.Table) (rx count : Nat) : Bool :=
  t.cells.next == 3 &&
  Tasks.Selection.readCell t 1 .mutex 2 == some (EchoLock.stats rx 0) &&
  Tasks.Selection.readCell t 2 .atomic 3 == some (EchoCounter.word count)

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let b : Raw.Budget := ⟨106,4⟩
  let a := HostReserve.VC.actual (budgets root 32 29) grant input
  let picks := List.replicate 7 (1,false) ++ [(1,true)]
  let some (p,q,r) := Configured.replay bs a 57 20 b picks | bad "launch"
  let m := Configured.activeAt p a 57 20 b
  let all := Segments.tables p b m (Segments.room b r) r
  let [born,pending,afterLock,afterAdd,retired] := all | bad "one-worker length"
  unless q.ctrl.ticks == 28 && Segments.room b r == 106 &&
      all.all (fun t => t.tasks.next == 3 && atTick t 1 62) &&
      atTick born 2 0 && cells born 0 0 && atTick pending 2 1 && cells pending 0 0 &&
      atTick afterLock 2 94 && cells afterLock 1 0 && atTick afterAdd 2 99 && cells afterAdd 1 1 do
    bad "worker prefixes"
  let some (.done 14 value) := retired.tasks.read 2 | bad "return"
  unless value == Raw.Full.unit && cells retired 1 1 && (Segments.choices p b m retired).isEmpty &&
      (Segments.tables p b m 0 r).length == 1 do bad "endpoints"
  let short : Raw.Budget := ⟨105,4⟩
  let limited := Configured.activeAt p a 57 20 short
  unless (Segments.choices p short limited afterAdd).isEmpty &&
      (Segments.choices p b m (pending.replaceCell 1 none)).isEmpty &&
      (Segments.choices p b m (afterLock.replaceCell 2 none)).isEmpty &&
      (Configured.turns m [(3,true)] r).isNone do bad "refusals"
  let more := picks ++ [(1,false),(1,false),(1,true)]
  let some (p,_,pair) := Configured.replay bs a 57 20 b more | bad "siblings"
  let base := Configured.activeAt p a 57 20 b
  let prefixes := Segments.tables p b base 2 pair
  let expected := [(0,0),(1,0),(94,0),(1,1),(0,1),(1,1),(0,94)]
  unless Segments.room b pair == 212 && prefixes.length == expected.length do bad "prefix count"
  for (t,(i,j)) in prefixes.zip expected do
    unless t.tasks.next == 4 && atTick t 1 84 && atTick t 2 i && atTick t 3 j &&
        cells t (if i == 94 || j == 94 then 1 else 0) 0 do bad s!"prefix {i} {j}"
  IO.println "Echo checked five single-worker prefixes, seven two-worker prefixes through two turns, a cut at 105 steps and three invalid selections."
