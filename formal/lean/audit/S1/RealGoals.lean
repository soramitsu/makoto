import DataGoalRule
import DataGoalLevel
import DataBytes
import Lean.Data.Json

/- Observe every function with a body, including tests, in Core order.
   real_goals.py builds RealGoalsPrinter.lean from the original DataGoalVM
   printer so the archived and fresh comparisons use one normal form. -/
import RealGoalsPrinter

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
  let lines := (goals p f).map (realGoalRows p f)
  Json.mkObj [("id", toJson i), ("name", toJson s!"{f.name.modName}::{f.name.name}"),
              ("static", toJson (Calls.function handed p f)), ("goals", toJson lines)]

def main (files : List String) : IO Unit := do
  for file in files do
    let bytes := (← IO.FS.readBinFile file).data.toList
    let some p := decoded bytes | failed s!"cannot decode canonical Core {file}"
    let some entry := p.entry | failed s!"missing entry {file}"
    let rows := p.fns.zipIdx.filterMap fun (f,i) =>
      if f.body.isSome then some (body p f i) else none
    let result := Json.mkObj [("name", toJson p.package), ("entry", toJson entry),
        ("accepted", toJson (Calls.accepts handed p)), ("layered", toJson (layered p)),
        ("run", toJson (observeEntry p entry)), ("bodies", toJson rows)]
    IO.FS.writeFile (file ++ ".lean-observation") result.compress
