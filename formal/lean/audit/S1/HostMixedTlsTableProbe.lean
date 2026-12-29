import HostMixedTlsTable

/-! Keep the generated helper row separate from the extended rows.
    Check the entire comparison, including a body edit that leaves
    both the function slots and their row counts unchanged. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("TLS ordered table " ++ msg))

private def functionChecks (p : Schema.Program) (actual : Tls.Packet) : IO Unit := do
  let rows := actual.1
  unless Tls.labels rows == Tls.counts && (rows.map Prod.snd).flatten.length == 99 do
    bad "function inventory"
  let [a,b,c,d,e] := rows | bad "body count"
  for edited in [[a,b,c,d],[a,b,c,d,e,e],[a,b,b,d,e],[a,c,b,d,e]] do
    if Tls.same actual (edited,actual.2) then bad "omitted, extra, duplicate or swapped body"
  for ((i,gs),k) in rows.zipIdx do
    let some f := p.fns[i]? | bad "missing body"
    unless (Goal.goals p f).isSome == (i == 5) do bad "wrong ordinary coverage"
    for (g,j) in gs.zipIdx do
      if Tls.same actual (rows.set k (i,gs.set j {g with claim := .prop false}),actual.2) then
        bad s!"changed claim in {i} at {j}"
  let g :: next :: tail := e.2 | bad "short entry table"
  let replace := fun gs => Tls.same actual (rows.set 4 (9,gs),actual.2)
  if replace (next::g::tail) || replace (g::g::tail) || replace (g::tail) ||
      replace ({g with binders := []}::next::tail) || replace ({g with hyps := []}::next::tail) ||
      replace ({g with site := none}::next::tail) || replace ({g with cls := .assertion}::next::tail) then
    bad "changed order, metadata or premises"

private def exampleChecks (actual : Tls.Packet) : IO Unit := do
  let xs := actual.2
  unless xs.length == 10 && xs.flatten.length == 20 do bad "example inventory"
  if Tls.same actual (actual.1,xs.reverse) || Tls.same actual (actual.1,xs.tail) then
    bad "wrong groups"
  for (group,k) in xs.zipIdx do
    for ((kind,_),j) in group.zipIdx do
      if Tls.same actual (actual.1,xs.set k (group.set j (kind,.prop false))) then
        bad s!"changed example in {k} at {j}"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "tls.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := WindowRows.decode bs | bad "invalid program"
  let some actual := Tls.generate p | bad "missing table"
  unless (Tls.check bs actual).isSome do bad "release rejected"
  functionChecks p actual
  exampleChecks actual
  let some source := String.fromUTF8? bs.toByteArray | bad "text"
  let changed := (source.replace "\"value\":\"10000\"" "\"value\":\"9223372036854775807\"").toUTF8.data.toList
  let some edit := WindowRows.decode changed | bad "invalid edited program"
  let some other := Tls.generate edit | bad "edited program lost its rows"
  unless Tls.labels other.1 == Tls.counts && !Tls.same actual other do bad "stale table"
  if (Tls.check changed actual).isSome then bad "old questions accepted with changed body"
  IO.println "TLS checked 99 function and 20 example questions. The host extension supplied 86 questions in four bodies. Refused 119 changed claims, altered tables and a same-count body edit."
