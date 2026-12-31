import HostTypedBindingsPair

/-! Check the two independently staged Windows packet trees. This probe
    covers file identities and canonical receipts without rerunning the
    full source and scheduler replay. -/
open Makoto.S1 NativeProof EvidenceReplay
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"Windows packet binding: {why}")

private def load (dir name : String) : IO (Bytes × List Bytes) := do
  let root := System.FilePath.mk dir / name
  let file := (← IO.FS.readBinFile (root / "ofuda")).data.toList
  let count := ((← root.readDir).filter fun e => e.fileName.endsWith ".cert").size
  let mut files := []
  for i in [:count] do
    files := (← IO.FS.readBinFile (root / s!"{i}.cert")).data.toList :: files
  return (file,files.reverse)

/-- Preserve JSON syntax and digest width while changing a single field. -/
private def changed (bytes : Bytes) (field : String) : IO Bytes := do
  let some s := String.fromUTF8? bytes.toByteArray | bad "UTF-8"
  let marker := "\"" ++ field ++ "\":\"sha256:"
  let a :: b :: rest := s.splitOn marker | bad field
  let replacement := if b.startsWith "0" then "1" else "0"
  let parts := a :: (replacement ++ (b.drop 1).toString) :: rest
  return (String.intercalate marker parts).toUTF8.data.toList

private def controls (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes) :
    IO Unit := do
  let check := Ofuda.Files.check
  let a :: b :: rest := xs | bad "insufficient receipts"
  if (check (0 :: bs) xf xs yf ys).isSome then bad "changed Core"
  if (check bs yf ys xf xs).isSome then bad "reversed targets"
  if (check bs xf xs xf xs).isSome then bad "repeated target"
  if (check bs xf xs yf xs).isSome then bad "cross-target evidence"
  for key in ["core","evidence","base","build","definitions","prelude","goal"] do
    let edit ← changed xf key
    if (Ofuda.decode edit).isNone then bad s!"invalid control for {key}"
    if (check bs edit xs yf ys).isSome then bad s!"changed {key}"
  for edits in [b :: rest,b :: a :: rest,a :: a :: rest,a :: xs,(0 :: a) :: b :: rest] do
    if (check bs xf edits yf ys).isSome then bad "changed evidence list"

private def expected : List (String × Nat) :=
  [("gate",8),("codec",52),("divrem",42),("fill",54),("ledger",77),("mask",11),
   ("octet",11),("pair",20),("search",53),("transfer",28),("workspace",80),
   ("crypto",43),("files",16),("tls",119),("echo",233)]

def main (args : List String) : IO Unit := do
  let [inputs,x64,arm] := args | bad "inputs x86_64 aarch64"
  let mut builds : Option (Bytes × Bytes) := none
  let mut total := 0
  for (name,count) in expected do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let (xf,xs) ← load x64 name
    let (yf,ys) ← load arm name
    let some (x,y) := Ofuda.Files.check bs xf xs yf ys | bad name
    unless x.header.package == name && y.header.package == name &&
        xs.length == count && ys.length == count do bad s!"{name} inventory"
    if let some pair := builds then
      unless pair == (x.build,y.build) do bad s!"{name} mixed tools"
    builds := some (x.build,y.build)
    total := total + count
    if name == "gate" then controls bs xf xs yf ys
    IO.println s!"{name} bound {count} evidence files on each target"
    (← IO.getStdout).flush
  unless total == 847 do bad "total"
  IO.println "Bound 15 Core inputs, 30 ordered bases and 1,694 evidence files. Rejected 16 mutations."
