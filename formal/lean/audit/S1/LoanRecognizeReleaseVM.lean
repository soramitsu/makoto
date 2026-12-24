import Lean
import LoanRecognizeRelease

open Makoto.S1 NativeProof EvidenceReplay
open Loans.Nested.Borrow
open Joint.Combined.Structured.Nested.Canonical.Recognize
open Sequence.Certificates

private def bytes (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList

private def goals (raw : String) : Except String (List (String × String)) := do
  let doc ← Lean.Json.parse raw
  let rows ← (← doc.getObjVal? "goals").getArr?
  rows.toList.mapM fun j => do
    return (← (← j.getObjVal? "id").getStr?,← (← j.getObjVal? "statement").getStr?)

private def load (p : System.FilePath) (prelude : Bytes) : IO Issuance.Stream := do
  let ofuda ← bytes (p / "arith.ofuda")
  let some doc := CoreVC.Native.Verify.parse 64 ofuda | throw (IO.userError "invalid Ofuda")
  let some m := Issuance.ledger doc | throw (IO.userError "invalid ledger")
  let statements ← IO.ofExcept (goals (← IO.FS.readFile (p / "inventory.json")))
  let files ← m.rows.mapM fun (_,_,h) => bytes (p / "arith.evidence" / (h.drop 7).toString)
  return ⟨ofuda,← bytes (p / "core.json"),← bytes (p / "definitions.txt"),prelude,statements,files⟩

private def transpose {α : Type} : List α → List α
  | x::y::xs => y::x::xs
  | xs => xs

private def changed (data : Bytes) (before after : String) : IO Bytes := do
  let some body := String.fromUTF8? ⟨data.toArray⟩ | throw (IO.userError "wrong UTF-8")
  let edit := body.replace before after
  if edit == body then throw (IO.userError s!"mutation unavailable {before}")
  return edit.toUTF8.data.toList

private def label (tag : String) (data : Bytes) : IO String := do
  let some h := Identity.hash tag data | throw (IO.userError "no digest")
  return h

private def refuse (name pin : String) (data : Issuance.Stream) : IO Unit := do
  if (Issuance.read pin data).isSome then throw (IO.userError s!"accepted {name}")

private def check (x other : Issuance.Stream) (pin : String) (width : Nat) : IO Unit := do
  let some a := Issuance.read pin x | throw (IO.userError "rejected authentic input")
  let n := x.input.evidence.length
  unless a.count == width && a.fuel == 7 + 3 * width && n == 23+2*width do
    throw (IO.userError "unexpected recognition")
  let d := x.input
  let b := other.input
  let file::more := d.evidence | throw (IO.userError "empty payload")
  let row::tail := d.statements | throw (IO.userError "empty statements")
  let edits : List Identity.Input :=
    [{d with core := b.core},{d with core := d.core ++ [0]},
     {d with definitions := d.definitions ++ [32]},{d with prelude := d.prelude ++ [10]},
     {d with evidence := more},{d with evidence := file::file::more},
     {d with evidence := transpose d.evidence},{d with evidence := (file ++ [32])::more},
     {d with evidence := b.evidence},{d with statements := tail},
     {d with statements := transpose d.statements},{d with statements := row::row::tail},
     {d with statements := (row.1,row.2 ++ " ")::tail},{d with statements := b.statements}]
  for (input,i) in edits.zipIdx do
    refuse s!"input {i}" pin ⟨x.ofuda,input⟩
  refuse "wrong release" (← label "ofuda" other.ofuda) x
  refuse "trailing zero" pin {x with ofuda := x.ofuda ++ [0]}
  let headerChanges := [("\"stage\":\"S0\"","\"stage\":\"S1\""),
    ("\"ukehi_rules\":2","\"ukehi_rules\":3"),("\"status\":\"proved\"","\"status\":\"open\""),
    ("\"assumptions\":[]","\"assumptions\":[1]"),("\"depends_on\":[]","\"depends_on\":[1]"),
    ("\"assumed\":0","\"assumed\":1"),("\"version\":\"4\"","\"version\":\"3\"")]
  for (before,after) in headerChanges do
    let ofuda ← changed x.ofuda before after
    refuse before (← label "ofuda" ofuda) ⟨ofuda,d⟩
  let some c := EvidenceRead.read file | throw (IO.userError "missing receipt")
  let changes := [(c.id,"changed"),(c.profile,"makoto-linear/3"),
      (Identity.spell c.base,Identity.spell c.goal),(Identity.spell c.goal,Identity.spell c.base)]
  for (before,after) in changes do
    let replacement ← changed file before after
    let ofuda ← changed x.ofuda (← label "evidence" file) (← label "evidence" replacement)
    refuse before (← label "ofuda" ofuda) ⟨ofuda,{d with evidence := replacement::more}⟩
  IO.println s!"{n} positions, {x.ofuda.length} Ofuda bytes, {d.core.length} Core bytes, {a.fuel} syntax fuel, {a.count} temporaries."
  IO.println s!"Rejected {edits.length+2} input changes, {headerChanges.length} rehashed headers, {changes.length} rehashed receipt substitutions."

def main (args : List String) : IO Unit := do
  let [prelude,one,two,first,second] := args | throw (IO.userError "expected 5 arguments")
  let library ← bytes prelude
  let old ← load one library
  let new ← load two library
  check old new first 2
  check new old second 3
