import LocalWire
import ArenaFields

/-!
The allocation stream also carries a compact owner record before each
batch. Retain that field byte for byte. The caller compares the whole field
with the encoding of the fixture. Decode D images as the little-endian
word used by ArenaFields. Re-encoding rules out padding, short images,
extra bytes, alternate decimal spellings and an incorrect slab size.
-/
namespace NativeProof.LocalArenaWire
open LocalFrame (Field Row)
open LocalWireBytes (pack unpack hex unhex)
open LocalDecimal (encode decode)

inductive Item where
  | owner (json : Field)
  | base (address : Nat)
  | event (e : Arena.Event)
  | descriptor (v : ArenaFields.Sample)

def row : Item → Row
  | .owner json => [json]
  | .base p => [[66], encode p, encode 30720]
  | .event (.grant b) => [[65], encode b.serial, encode b.base, encode b.size]
  | .event (.free b) => [[70], encode b.serial, encode b.base, encode b.size]
  | .descriptor v => [[68], encode v.1, hex (TableABI.word 24 v.2)]

def fits : Item → Bool
  | .owner json => json.head? == some 123 && json.getLast? == some 125
  | .base p => decide (p < 2^64)
  | .event (.grant b) | .event (.free b) =>
    decide (b.serial < 2^64 ∧ b.base < 2^64 ∧ b.size < 2^64)
  | .descriptor v => decide (v.1 < 2^64 ∧ v.2 < 256^24)

private def block (i p n : Field) : Option Arena.Block := do
  return ⟨← decode i, ← decode p, ← decode n⟩

private def candidate : Row → Option Item
  | [json] => some (.owner json)
  | [[66], p, _] => Item.base <$> decode p
  | [[65], i, p, n] => (Item.event ∘ Arena.Event.grant) <$> block i p n
  | [[70], i, p, n] => (Item.event ∘ Arena.Event.free) <$> block i p n
  | [[68], p, image] => do
    return .descriptor (← decode p, TableABI.little (← unhex image))
  | _ => none

def parse (r : Row) : Option Item :=
  (candidate r).filter (fun x => fits x && row x == r)

private theorem number {n : Nat} (lt : n < 2^64) : decode (encode n) = some n :=
  LocalDecimal.decode_iff.mpr ⟨rfl, lt⟩

private theorem typed (x : Item) (ok : fits x = true) : candidate (row x) = some x := by
  cases x with
  | owner => rfl
  | base => simp [row, candidate, number (of_decide_eq_true ok)]
  | event e =>
    cases e <;> simp only [fits, decide_eq_true_eq] at ok <;>
      simp [row, candidate, block, number ok.1, number ok.2.1, number ok.2.2]
  | descriptor v =>
    simp only [fits, decide_eq_true_eq] at ok
    simp [row, candidate, number ok.1, LocalWireBytes.images, TableABI.roundtrip _ _ ok.2]

theorem parse_iff {r : Row} {x : Item} :
    parse r = some x ↔ r = row x ∧ fits x = true := by
  rw [parse, Option.filter_eq_some_iff]
  constructor
  · intro h
    obtain ⟨fit, eq⟩ := Bool.and_eq_true_iff.mp h.2
    exact ⟨(eq_of_beq eq).symm, fit⟩
  · rintro ⟨rfl, fit⟩
    exact ⟨typed x fit, by simp [fit]⟩

private def many : LocalFrame.Rows → Option (List Item)
  | [] => some []
  | r :: rs => do return (← parse r) :: (← many rs)

private theorem many_iff {rs : LocalFrame.Rows} {xs : List Item} :
    many rs = some xs ↔ rs = xs.map row ∧ xs.all fits = true := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp [many]
  | cons r rs ih =>
    cases xs <;> simp [many, bind, Option.bind_eq_some_iff, pure, ih, parse_iff] <;> grind

def read (raw : List Nat) : Option (List Item) := (LocalFrame.read raw).bind many

def good (xs : List Item) := xs.all fits && LocalFrame.valid (xs.map row)
def codes (xs : List Item) := (xs.map row).map (pack ∘ LocalFrame.line)
def check (ns : List Nat) (xs : List Item) := good xs && ns == codes xs

theorem read_iff {bs : List Nat} {xs : List Item} :
    read bs = some xs ↔ bs = LocalFrame.render (xs.map row) ∧ good xs = true := by
  simp only [read, Option.bind_eq_some_iff, LocalFrame.read_iff, many_iff, good,
    Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨eq, ok⟩, rfl, fitsAll⟩
    exact ⟨eq, fitsAll, ok⟩
  · rintro ⟨eq, fitsAll, ok⟩
    exact ⟨_, ⟨eq, ok⟩, rfl, fitsAll⟩

theorem recover {ns : List Nat} {xs : List Item} (ok : check ns xs = true) (raw : List Nat) :
    read raw = some xs ↔ raw = LocalWire.bytes ns := by
  obtain ⟨fit, seen⟩ := Bool.and_eq_true_iff.mp ok
  have valid := (Bool.and_eq_true_iff.mp fit).2
  have eq : LocalWire.bytes ns = LocalFrame.render (xs.map row) := by
    rw [eq_of_beq seen, LocalWire.bytes, codes, List.map_map, LocalFrame.render]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact LocalWireBytes.recover (LocalFrame.lineBytes (LocalFrame.rowValid valid hr))
  simp [read_iff, fit, eq]

theorem controls :
    let image := hex (TableABI.word 24 1)
    let field := [[68],encode 16,image]
    (parse field).isSome = true ∧
    (parse [[68],encode 16,image.drop 2]).isNone = true ∧
    (parse [[68],encode 16,image ++ [48,48]]).isNone = true ∧
    (parse [[68],encode 16,[45]]).isNone = true ∧
    (parse [[66],encode 16,encode 30719]).isNone = true ∧
    (parse [[65],[48,49],encode 16,encode 8]).isNone = true ∧
    (parse [[70],encode 1,encode (2^64),encode 8]).isNone = true ∧
    fits (.descriptor (16,256^24)) = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``controls
  checkNativeProofAxioms ``parse_iff
  checkNativeProofAxioms ``read_iff
  checkNativeProofAxioms ``recover

end NativeProof.LocalArenaWire
