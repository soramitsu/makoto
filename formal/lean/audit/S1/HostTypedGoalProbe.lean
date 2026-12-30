import HostTypedGoalCheck

/-! Rebuild just the public labels and their original statement bytes.
    The paired scheduler and receipt checks run on the same frozen files.
    Mutate both architectures in lockstep to preserve pairing. -/
open Makoto.S1 NativeProof EvidenceReplay CoreVC.Native
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError ("Windows goal: " ++ msg))

private def load (dir name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (System.FilePath.mk dir / name / "ofuda")).data.toList

private def changed (bytes : Bytes) (field : String) : IO Bytes := do
  let some doc := String.fromUTF8? bytes.toByteArray | bad "UTF-8"
  let marker := "\"" ++ field ++ "\":\"sha256:"
  let a :: b :: rest := doc.splitOn marker | bad field
  let other := if b.startsWith "0" then "1" else "0"
  let parts := a :: (other ++ (b.drop 1).toString) :: rest
  return (String.intercalate marker parts).toUTF8.data.toList

private def controls (bs xf yf : Bytes) (p : Schema.Program) (t : Packet)
    (x : Ofuda.Files.Ledger) : IO Unit := do
  for field in ["definitions","prelude","goal"] do
    let a ← changed xf field
    let b ← changed yf field
    let some left := Ofuda.Files.decode a | bad "edited left header"
    let some right := Ofuda.Files.decode b | bad "edited right header"
    unless Ofuda.paired left.header right.header && left.definitions == right.definitions &&
        left.prelude == right.prelude do bad "control broke pairing"
    if (Ofuda.Files.goalCheck bs a b).isSome then bad ("joint change " ++ field)
  if (Ofuda.Files.goalCheck bs.dropLast xf yf).isSome then bad "truncated Core"
  let some ((key,claim)::_) := Ofuda.labels p t x.header | bad "no claims"
  let some first := x.header.entries[0]? | bad "missing goal"
  let altered := match claim with
    | .obligation g => Ukehi.Claim.obligation {g with claim := g.claim.not}
    | .example term => .example term.not
  let some wrong := Canonical.statement p (key,altered) | bad "changed claim did not print"
  let some good := Canonical.statement p (key,claim) | bad "claim did not print"
  for text in [wrong,good ++ "\n"] do
    let some digest := SHA256.tagged "goal" (Ofuda.Files.goalBytes x text) | bad "changed bytes"
    if digest == first.goal then bad "changed statement accepted"
  let a : Canonical.Origin := ⟨1,true,"a",.prop true⟩
  let b := {a with name := "b"}
  if (Canonical.recover [] 1 true (.prop true)).isSome ||
      (Canonical.recover [a,b] 1 true (.prop true)).isSome then bad "missing or ambiguous binder"

private def expected : List (String × Nat) :=
  [("gate",8),("codec",52),("divrem",42),("fill",54),("ledger",77),("mask",11),
   ("octet",11),("pair",20),("search",53),("transfer",28),("workspace",80),
   ("crypto",43),("files",16),("tls",119),("echo",233)]

def main (args : List String) : IO Unit := do
  let [inputs,x64,arm] := args | bad "inputs x86_64 aarch64"
  let mut total := 0
  for (name,count) in expected do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let xf ← load x64 name
    let yf ← load arm name
    let some (p,t,x,y) := Ofuda.Files.goalCheck bs xf yf | bad name
    unless p.package == name && x.header.entries.length == count && y.header.entries.length == count do
      bad ("inventory " ++ name)
    if name == "gate" then controls bs xf yf p t x
    total := total + count
    IO.println s!"{name} matched {count} statement digests on both targets"
    (← IO.getStdout).flush
  unless total == 847 do bad "goal count"
  IO.println "Matched 847 regenerated statements to 1,694 Windows goal fields. Rejected eight controls."
