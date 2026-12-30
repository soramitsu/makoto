import HostTypedMeaningWindows

/-! One declaration pass over the original decoded bytes, independent
    of the scheduler, drivers and replay rows. Keep the concrete guard
    mismatch as a checked theorem in HostTypedMeaningTotal. -/

open Makoto.S1 Raw.Full.Goal WindowsMeaning
set_option autoImplicit false
set_option maxRecDepth 16384

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"Windows specification meaning: {why}")

private def mutate (bs : List UInt8) (a b : String) : IO Unit := do
  let some text := String.fromUTF8? bs.toByteArray | bad "UTF-8"
  let changed := text.replace a b
  if changed == text then bad "no edit"
  let edit := changed.toUTF8.data.toList
  unless (Raw.decodeAll edit).isSome do bad "malformed edit"
  if (WindowsMeaning.check edit).isSome then bad s!"accepted edit {a}"

private def guardControls (p : Schema.Program) (bs : List UInt8) : IO Unit := do
  let some f := p.fns.find? visit | bad "visit"
  if visit {f with requires := []} || visit {f with ensures := []} then bad "erased guard or result"
  let [plus,total] := p.specFns | bad "Workspace declarations"
  for edit in [{total with requires := []}, {total with decreases := []},
      {total with body := plus.body}] do
    if (select {p with specFns := [plus,edit]}).isSome then bad "edited recursion"
  mutate bs "\"Int\":\"8\"" "\"Int\":\"9\""
  mutate bs "\"name\":\"visit\"" "\"name\":\"other\""

private def expected : List (String × Nat × Table) :=
  [("codec",2,.acyclic),("crypto",3,.acyclic),("divrem",4,.acyclic),("echo",2,.service),
   ("files",0,.acyclic),("fill",0,.acyclic),("gate",0,.acyclic),("ledger",1,.sum),
   ("mask",1,.acyclic),("octet",0,.acyclic),("pair",0,.acyclic),("search",1,.acyclic),
   ("tls",0,.acyclic),("transfer",0,.acyclic),("workspace",2,.total)]

def main (args : List String) : IO Unit := do
  let [inputs] := args | bad "inputs"
  let mut total := 0
  for (name,count,table) in expected do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let some (p,t) := WindowsMeaning.check bs | bad name
    unless p.package == name && p.specFns.length == count && decide (t = table) do bad name
    match table with
    | .sum => mutate bs "\"Int\":\"1\"" "\"Int\":\"2\""
    | .total => guardControls p bs
    | .service => mutate bs "\"Int\":\"48\"" "\"Int\":\"49\""
    | .acyclic => if name == "codec" && (WindowsMeaning.check bs.dropLast).isSome then bad "truncated"
    total := total + count
    IO.println s!"{name} checked {count} specification declarations"
    (← IO.getStdout).flush
  unless total == 16 do bad "declaration count"
  IO.println "Checked 16 specification declarations in 15 Windows packages. Rejected ten controls."
