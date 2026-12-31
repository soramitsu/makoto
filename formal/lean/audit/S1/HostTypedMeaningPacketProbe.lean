import HostTypedMeaningPacket

/-! Inspect the generated packet used by the paired release. This pass
    checks the transfer conditions, not the evidence files themselves. -/
open Makoto.S1 Raw.Full.Goal WindowsMeaning Bounded
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (why : String) : IO α := throw (IO.userError ("Claim transfer " ++ why))

private def atRow (t : Packet) (i : Nat) : IO Obligation := do
  let some (.obligation g) := (published t)[i]? | bad s!"position {i}"
  return g

private def dropped (p : Schema.Program) (r : Table) (g : Obligation) (h : Term) : IO Unit := do
  unless h ∈ g.hyps do bad "absent premise"
  if question p r {g with hyps := g.hyps.filter (· != h)} then bad "lost premise"

private def single (w : Schema.IntTy) (x : Int) :=
  Term.node (.Seq (.Int w)) .list (.cons (.int x) .nil)

private def ledgerEdits (p : Schema.Program) (t : Packet) : IO Unit := do
  let g ← atRow t 11
  unless !ordinary g && restored p g do bad "sequence row"
  if question p .sum {g with claim := .prop false} then bad "false declaration"
  let x := Term.var (.free 2 (.Int .U64))
  dropped p .sum g (x.range .U64)
  dropped p .sum g (bounds .word (.var (.free 3 (.Seq (.Int .U64)))))
  if question p .sum {g with binders := g.binders.filter (·.id != 3)} then bad "missing binder"
  for n in [(-1 : Int),18446744073709551616] do
    if Bounded.closed p .sum (.app 0 (.cons (single .U64 n) .nil)) then bad "word domain"
  let wrong := {g with claim := .app 0 (.cons (single .U8 0) (.cons (.int 1) .nil))}
  if scan p .sum wrong wrong.claim then bad "sum arity"

private def echoEdits (p : Schema.Program) (t : Packet) : IO Unit := do
  let g ← atRow t 80
  dropped p .service g ((Term.var (.free 4 (.Array (.Int .U8) 8))).eq
    (.var (.free 2 (.Slice (.Int .U8)))))
  if question p .service {g with binders := g.binders.filter (·.id != 14)} then bad "loan bound"
  for n in [(-1 : Int),256] do
    if Bounded.closed p .service (.app 1 (.cons (single .U8 n) .nil)) then bad "byte domain"
  if Bounded.closed p .service (.app 0 (.cons (single .U8 48) .nil)) then bad "decimal arity"

private def packetInventory : List (String × Nat) :=
  [("ledger",77),("echo",233),("codec",52),("crypto",43),("divrem",42),("files",16),("fill",54),
   ("gate",8),("mask",11),("octet",11),("pair",20),("search",53),("tls",119),("transfer",28),
   ("workspace",80)]

def main (args : List String) : IO Unit := do
  let [inputs] := args | bad "inputs"
  let mut visible := 0
  let mut internal := 0
  let mut seq := 0
  for (name,count) in packetInventory do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let some (p,t,r) := Bounded.check bs | bad name
    unless p.package == name && (published t).length == count do bad "packetInventory"
    let affected := (Carriers.rows t).filter fun c =>
      match c with
      | .obligation g => !ordinary g
      | _ => false
    unless affected.length == (if name == "ledger" then 13 else 0) do bad "sequence count"
    if name == "ledger" then ledgerEdits p t
    if name == "echo" then echoEdits p t
    if name == "gate" && (Bounded.check bs.dropLast).isSome then bad "truncation"
    visible := visible + count
    internal := internal + (extra t).length
    seq := seq + affected.length
    IO.println s!"{name} checked {count} public and {(extra t).length} internal claims on {repr r}"
    (← IO.getStdout).flush
  unless visible == 847 && internal == 5 && seq == 13 do bad "coverage"
  IO.println "Checked transfer of 847 public and 5 internal claims. Reproved 13 sequence declarations and rejected 13 controls."
