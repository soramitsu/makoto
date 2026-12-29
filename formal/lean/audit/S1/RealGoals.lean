import DataGoalRule
import DataGoalLevel
import DataLawRoutes
import DataExampleTranscript
import DataLemmaQuestions
import DataSpecQuestions
import DataBytes
import Lean.Data.Json

/- Observe every function with a body, including tests, in Core order.
   real_goals.py builds RealGoalsPrinter.lean from the original DataGoalVM
   printer so the archived and fresh comparisons use one normal form. -/
import RealGoalsPrinter
import RealGoalsGenerator

open Makoto.S1 Schema Raw Full Goal
open Lean (Json toJson)

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

-- Packing one byte into a growing big integer at a time is quadratic on
-- a linked library. Split large inputs, preserving the exact byte count.
private def joinBytes (a b : Windows.CoreBytes.Bytes) : Windows.CoreBytes.Bytes :=
  (a.1 + b.1, a.2 + (b.2 <<< (8 * a.1)))

private theorem joinPack (a b : List UInt8) :
    joinBytes (pack a) (pack b) = pack (a ++ b) := by
  apply Prod.ext
  · simp [joinBytes, pack]
  · change little a + (little b <<< (8 * a.length)) = little (a ++ b)
    rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (little b)]
    induction a with
    | nil => simp [little]
    | cons x xs ih =>
      simp only [List.cons_append, little, List.length_cons, Nat.pow_succ', ← ih]
      simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private def packBlocks : Nat → List UInt8 → Windows.CoreBytes.Bytes
  | 0, xs => packQuick xs
  | k+1, xs =>
    let n := xs.length / 2
    if n < 512 then packQuick xs else
      joinBytes (packBlocks k (xs.take n)) (packBlocks k (xs.drop n))

theorem balancedPack (k : Nat) (xs : List UInt8) : packBlocks k xs = pack xs := by
  induction k generalizing xs with
  | zero => exact packQuickEq xs
  | succ k ih =>
    simp only [packBlocks]
    split
    · exact packQuickEq xs
    · rw [ih, ih, joinPack, List.take_append_drop]

-- Same canonical round trip as Raw.decodeAll, using balancedPack.
private def decoded (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packBlocks 20 bytes))
  Schema.decode tree

private def observeEntry (p : Program) (i : Nat) : String :=
  match Calls.enter p i [] ⟨100000,256⟩ 200000 with
  | .success out => match out.value.kind with
    | .unit => "unit"
    | .number n .U8 => s!"u8 {n}"
    | _ => "other"
  | .rejected why site ticks => s!"{reprStr why} at {site} in {ticks} ticks"

private def body (p : Program) (f : Func) (i : Nat) : Json :=
  -- A call-site proof of the instantiated law is an additional requirement
  -- of this model. Keep its full text separate from Ukehi's obligations.
  let chosen := realQuestions p f
  let pairs := if chosen.isSome then none else realPairRows p f
  let generated : Option (List Obligation) := chosen <|> (pairs.map fun _ => [])
  let parts := generated.map fun gs => gs.partition fun g => g.cls == .lemmaLaw
  let lines := pairs <|> (parts.map fun (_,gs) => realGoalRows p f gs)
  let laws := parts.map fun (gs,_) => realGoalRows p f gs
  let proofs := parts.map fun (gs,_) => gs.map (Laws.accepts p)
  Json.mkObj [("id", toJson i), ("name", toJson s!"{f.name.modName}::{f.name.name}"),
              ("static", toJson (Calls.function handed p f)), ("goals", toJson lines),
              ("lemma_laws", toJson laws), ("law_checks", toJson proofs)]

private def declaration (kind : String) (name : QName) (rows : Option (List String)) : Json :=
  Json.mkObj [("kind", toJson kind), ("name", toJson s!"{name.modName}::{name.name}"), ("goals", toJson rows)]

private def exampleRows (p : Program) (qs : List (ExampleGoals.Kind × Term)) : List String := Id.run do
  let mut rows := #[]
  let mut defined := 0
  let mut refined := 0
  let mut outcomes := 0
  for (kind,t) in qs do
    let suffix := s!" [] [] {realExampleTerm p t}"
    match kind with
    | .specWf =>
      defined := defined + 1
      rows := rows.push s!"#d.spec_wf.{defined}{suffix}"
    | .refinement =>
      refined := refined + 1
      rows := rows.push s!"#d.refinement.{refined}{suffix}"
    | .example =>
      outcomes := outcomes + 1
      rows := rows.push s!"#d.example.{outcomes}{suffix}"
  return rows.toList

private def declarations (p : Program) : List Json :=
  let specs := p.specFns.zipIdx.map fun (s,i) =>
    let rows := (SpecQuestions.goals p i).map fun qs =>
      let lines := realGoalRows p (SpecQuestions.asFunc s) (qs.map (·.obligation))
      (lines.zip qs).map fun (line,q) =>
        if q.refinement then line.replace "#d.postcondition." "#d.refinement." else line
    declaration "spec_fn" s.name rows
  let lemmas := p.lemmas.zipIdx.map fun (l,i) =>
    let rows := (LemmaQuestions.goals p i).map fun gs =>
      (realGoalRows p (LemmaQuestions.asFunc l) gs).map fun row => row.replace "#d.lemma_law." "#d.lemma."
    declaration "lemma" l.name rows
  let examples := p.examples.map fun e =>
    declaration "example" e.name ((ExampleGoals.transcript p e).map (exampleRows p))
  specs ++ lemmas ++ examples

def main (files : List String) : IO Unit := do
  let includeDecls := files.head? == some "--declarations"
  for file in (if includeDecls then files.drop 1 else files) do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := decoded bytes | failed s!"cannot decode canonical Core {file}"
    let some entry := p.entry | failed s!"missing entry {file}"
    let rows := p.fns.zipIdx.filterMap fun (f,i) =>
      if f.body.isSome then some (body p f i) else none
    let result := Json.mkObj [("name", toJson p.package), ("entry", toJson entry),
        ("accepted", toJson (Calls.accepts handed p)), ("layered", toJson (layered p)),
        ("modeled", toJson (Laws.modeled p id)),
        ("declarations", if includeDecls then toJson (declarations p) else Json.null),
        ("run", toJson (observeEntry p entry)), ("bodies", toJson rows)]
    IO.FS.writeFile (file ++ ".lean-observation") result.compress
