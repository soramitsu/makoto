import HostTaskGrowthTables

/-! Check all four exact tables and reject changes to the reply,
    chosen id, fresh cursor and worker row. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open Growth
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo reply tables " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Growth.packet bs | bad "counterexample check"
  unless (Growth.packet (bs ++ [0])).isNone do bad "changed Core accepted"
  let .handoff q := Entry.Dispatch.start p Growth.input | bad "handoff"
  for yes in [false,true] do
    let some r := Growth.common p q yes | bad "common pool"
    for allow in [false,true] do
      let some (.running t) := Coverage.execute (current p) (.running r) (more yes allow)
        | bad "second reply"
      let some (.live 10 v) := t.tasks.read 1 | bad "parent"
      let some u := exactTurn p v yes allow | bad "clock cut"
      unless roster t yes allow && ended p u do bad "result"
      unless (exactTurn p v yes (!allow)).isNone do bad "flipped result"
      let stale := {v with aux := setSlot v.aux 35 (some (.optional (some (.task (firstFree yes - 1)))))}
      unless (exactTurn p stale yes allow).isNone do bad "reused task id"
      if roster {t with tasks.next := t.tasks.next + 1} yes allow then bad "advanced cursor"
      let row := if allow then none else some (.live 10 v)
      let wrong := {t with tasks := t.tasks.put (firstFree yes) row}
      if roster wrong yes allow then bad "altered worker"
      if yes then
        unless Again.atPC u == (if allow then 32 else 61) do bad "wrong continuation"
        unless cleared u allow do bad "left task right"
      else
        unless Again.atPC u == 55 do bad "moved spent parent"
  IO.println "Echo checked 4 exact reply tables at tick 88 and refused 16 altered results, ids, cursors or workers plus changed Core."
