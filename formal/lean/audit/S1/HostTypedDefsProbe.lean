import HostTypedDefsBinding

/-! A decoded Core, supplied prelude and the two independent Ofuda files
    for each Windows package. This test runs no scheduler or goal engine. -/
open Makoto.S1 NativeProof EvidenceReplay
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda
set_option autoImplicit false
set_option maxRecDepth 16384

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"Windows definition labels: {why}")

private def readFileBytes (path : System.FilePath) : IO Bytes :=
  return (← IO.FS.readBinFile path).data.toList

/-- Edit the canonical input, decode it again and check the definition
    labels alone. This avoids a vacuous refusal at the first Core digest. -/
private def sourceEdit (bs pre : Bytes) (x y : Files.Ledger) (fromText toText : String) : IO Unit := do
  let some text := String.fromUTF8? bs.toByteArray | bad "UTF-8"
  let next := text.replace fromText toText
  if next == text then bad s!"unchanged {fromText}"
  let some q := Raw.decodeAll next.toUTF8.data.toList | bad s!"decoding edit {fromText}"
  unless (Definitions.render q).isSome && !Definitions.bound q pre x y do
    bad s!"changed declaration {fromText}"

private def labelEdit (file : Bytes) (field : String) : IO Bytes := do
  let some text := String.fromUTF8? file.toByteArray | bad "UTF-8"
  let marker := "\"" ++ field ++ "\":\"sha256:"
  let [before,after] := text.splitOn marker | bad field
  let digit := if after.startsWith "0" then "1" else "0"
  let changed := (before ++ marker ++ digit ++ (after.drop 1).toString).toUTF8.data.toList
  unless (Files.decode changed).isSome do bad s!"invalid label edit {field}"
  return changed

private def controls (bs pre xf yf : Bytes) : IO Unit := do
  for field in ["prelude","definitions","core"] do
    let a ← labelEdit xf field
    let b ← labelEdit yf field
    for (l,r) in [(a,yf),(xf,b),(a,b)] do
      if (Definitions.check bs pre l r).isSome then bad s!"accepted {field}"
  for (c,d,a,b) in [(32::bs,pre,xf,yf),(bs,32::pre,xf,yf),(bs,pre,yf,xf),
      (bs,pre,xf,xf),(bs,pre,xf,32::yf)] do
    if (Definitions.check c d a b).isSome then bad "malformed or mismatched inputs"

private def inventory : List (String × Nat × Nat) :=
  [("codec",0,2),("crypto",0,3),("divrem",0,4),("echo",5,2),("files",0,0),("fill",0,0),
   ("gate",0,0),("ledger",0,1),("mask",0,1),("octet",0,0),("pair",0,0),("search",0,1),
   ("tls",0,0),("transfer",0,0),("workspace",0,2)]

def main (args : List String) : IO Unit := do
  let [inputs,x64,arm,source] := args | bad "inputs x86_64 aarch64 Prelude.lean"
  let pre ← readFileBytes source
  for (name,types,specs) in inventory do
    let bs ← readFileBytes (System.FilePath.mk inputs / (name ++ ".json"))
    let xf ← readFileBytes (System.FilePath.mk x64 / name / "ofuda")
    let yf ← readFileBytes (System.FilePath.mk arm / name / "ofuda")
    let some (p,x,y) := Definitions.check bs pre xf yf | bad name
    unless x.header.package == name && y.header.package == name &&
        p.types.length == types && p.specFns.length == specs do bad s!"inventory {name}"
    if name == "gate" then controls bs pre xf yf
    if name == "echo" then sourceEdit bs pre x y "\"name\":\"attempts\"" "\"name\":\"attempts2\""
    if name == "workspace" then sourceEdit bs pre x y "\"Int\":\"8\"" "\"Int\":\"9\""
    if name == "search" then sourceEdit bs pre x y "\"name\":\"j\"" "\"name\":\"k\""
    if name == "codec" then
      sourceEdit bs pre x y "\"Int\":\"256\"" "\"Int\":\"257\""
      let f :: tail := p.specFns | bad "codec"
      for fs in [tail,p.specFns.reverse] do
        if Definitions.bound { p with specFns := fs } pre x y then bad "dropped or reordered specs"
      for op in [Schema.SpecKind.Old f.body, .Call p.specFns.length [], .Local f.locals.length] do
        let q := { p with specFns := { f with body := { f.body with kind := op } } :: tail }
        if (Definitions.render q).isSome then bad "unsupported or dangling term"
    IO.println s!"{name} matched {types} types and {specs} specifications on both targets"
    (← IO.getStdout).flush
  IO.println "Bound 30 prelude and 30 regenerated definitions labels. Rejected 23 controls."
