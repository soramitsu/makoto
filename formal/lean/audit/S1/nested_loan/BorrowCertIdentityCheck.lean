import BorrowCertIdentity
import Lean.Data.Json

/-! Read the actual files as binary data. Confirm SHA-256 and ordered
rule-2 identities in the Lean VM independently of the Python reader. -/
open Lean NativeProof EvidenceReplay
open Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open Makoto.S1.CoreVC.Native.SHA256

private def stringAt (j : Json) (key : String) : Except String String :=
  j.getObjValAs? String key

private def rows (j : Json) (key : String) : Except String (List Json) := do
  return (← (← j.getObjVal? key).getArr?).toList

private def manifest (j : Json) : Except String Identity.Manifest := do
  let t ← j.getObjVal? "toolchain"
  unless (← (← t.getObjVal? "ukehi_rules").getNat?) = 2 &&
      (← stringAt t "saniwa_profile") = EvidenceSource.profile4 do throw "unexpected rule"
  let claims ← (← rows j "obligations").mapM fun g => do
    unless (← stringAt g "status") = "proved" do throw "unproved claim"
    return (← stringAt g "id",← stringAt g "goal",← stringAt g "evidence")
  return ⟨← stringAt j "core",← stringAt j "definitions",← stringAt t "prelude",
          ← stringAt t "build",← stringAt j "base",claims⟩

private def original (j : Json) : Except String (List (String × String)) := do
  unless (← (← j.getObjVal? "rules").getNat?) = 2 do throw "unexpected inventory"
  (← rows j "goals").mapM fun g => do return (← stringAt g "id",← stringAt g "statement")

private def binary (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList

private def evidence (folder : System.FilePath) (key : String) : IO Bytes := do
  let file := (key.drop 7).toString
  unless key.startsWith "sha256:" && file.length = 64 &&
      file.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "bad evidence path")
  binary (folder / "arith.evidence" / file)

private def one (archive releases : System.FilePath) (prelude definitions : Bytes)
    (k : Nat) (ofuda : String) : IO Unit := do
  let some r := published k | throw (IO.userError "unpublished index")
  let root := releases / s!"Index{k}"
  let file := root / "arith.ofuda"
  let bytes ← binary file
  unless (tagged "ofuda" bytes).map EvidenceDigest.spelling = some ofuda do
    throw (IO.userError "different manifest bytes")
  let some data := String.fromUTF8? ⟨bytes.toArray⟩ | throw (IO.userError "invalid Ofuda")
  let m ← IO.ofExcept (Json.parse data >>= manifest)
  let folder := archive / "s1" / "nested-indices"
  let inventory ← IO.FS.readFile (folder / s!"Index{k}.inventory.json")
  let source ← IO.ofExcept (Json.parse inventory >>= original)
  let core ← binary (folder / s!"Index{k}.core.json")
  let files ← m.rows.mapM fun (_,_,key) => evidence root key
  let a : Identity.Input := ⟨core,definitions,prelude,source,files⟩
  unless Identity.matchesAll a m r do throw (IO.userError s!"identity mismatch for Index{k}")
  if Identity.matchesAll {a with prelude := a.prelude ++ [0]} m r ||
     Identity.matchesAll {a with definitions := a.definitions ++ [32]} m r ||
     Identity.matchesAll {a with statements := a.statements.reverse} m r ||
     Identity.matchesAll {a with evidence := a.evidence.reverse} m r ||
     Identity.matchesAll a {m with build := "changed"} r then
    throw (IO.userError "accepted altered input")
  IO.println s!"Index{k} {ofuda} matched {source.length} statements, {files.length} files and five controls."

def main (args : List String) : IO Unit := do
  let archive :: releases :: prelude :: definitions :: expected := args
    | throw (IO.userError "missing archive paths")
  unless expected.length = 6 do throw (IO.userError "missing release IDs")
  let p ← binary prelude
  let d ← binary definitions
  for k in [0:6], key in expected do one archive releases p d k key
