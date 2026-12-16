import LocalWireBytes
import LocalDecimal
import LocalFrame

/-!
The C site supplies a schema. A numeric field, a tag and a byte image
have different interpretations even when their printed bytes coincide.
The schema fixes their positions. No line splitting or integer parsing
from the host is needed to recover the typed values.
-/
namespace NativeProof.LocalWire
open LocalWireBytes (pack unpack hex unhex)

inductive Atom where
  | tag (b : Nat)
  | num (n : Nat)
  | image (bs : TableABI.Raw)

abbrev Row := List Atom
abbrev Rows := List Row

def field : Atom → LocalFrame.Field
  | .tag b => [b]
  | .num n => LocalDecimal.encode n
  | .image xs => hex xs

def fits : Atom → Bool
  | .tag b => 65 ≤ b && b ≤ 90
  | .num n => decide (n < 2^64)
  | .image _ => true

inductive Kind where
  | tag | num | image

def kind : Atom → Kind
  | .tag _ => .tag
  | .num _ => .num
  | .image _ => .image

def parse : Kind → LocalFrame.Field → Option Atom
  | .tag, [b] => if 65 ≤ b ∧ b ≤ 90 then some (.tag b) else none
  | .tag, _ => none
  | .num, xs => Atom.num <$> LocalDecimal.decode xs
  | .image, xs => Atom.image <$> unhex xs

theorem typed (x : Atom) (ok : fits x = true) : parse (kind x) (field x) = some x := by
  cases x with
  | tag b =>
    have bound : 65 ≤ b ∧ b ≤ 90 := by simpa [fits] using ok
    simp [kind, field, parse, bound]
  | num n =>
    have eq : LocalDecimal.decode (LocalDecimal.encode n) = some n :=
      LocalDecimal.decode_iff.mpr ⟨rfl, of_decide_eq_true ok⟩
    simp [kind, field, parse, eq]
  | image xs => simp [kind, field, parse, LocalWireBytes.images]

private theorem pairOK (x : UInt8) :
    (LocalWireBytes.pair x).all LocalFrame.printable = true := by
  have h := x.toBitVec.isLt
  change x.toNat < 256 at h
  simp only [LocalWireBytes.pair, List.all_cons, Bool.and_eq_true, List.all_nil,
    LocalFrame.printable, decide_eq_true_eq, and_true, LocalWireBytes.digit]
  split <;> split <;> omega

private theorem printable (a : Atom) (ok : fits a = true) :
    LocalFrame.validField (field a) = true := by
  cases a with
  | tag b =>
    simp [fits] at ok
    simp [LocalFrame.validField, field, LocalFrame.printable]
    omega
  | num n =>
    simp only [LocalFrame.validField, field, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨LocalDecimal.nonempty n, fun b hb => by
      have h := LocalDecimal.digit hb
      simp [LocalFrame.printable]
      omega⟩
  | image xs =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      have pairs : ∀ xs : TableABI.Raw,
          (xs.flatMap LocalWireBytes.pair).all LocalFrame.printable = true := by
        intro xs
        induction xs <;> simp [pairOK, *]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, pairs (b :: bs)⟩

def fields (rs : Rows) := rs.map (List.map field)
def good (rs : Rows) := rs.all fun r => !r.isEmpty && r.all fits
def codes (rs : Rows) := (fields rs).map (pack ∘ LocalFrame.line)
def bytes (ns : List Nat) := (ns.map unpack).flatten

theorem framed {rs : Rows} (ok : good rs = true) : LocalFrame.valid (fields rs) = true := by
  apply List.all_eq_true.mpr
  intro row hr
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨size, fitsAll⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r mem)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simpa using size, List.all_eq_true.mpr ?_⟩
  intro f hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
  exact printable a (List.all_eq_true.mp fitsAll a ha)

def Matched (ns : List Nat) (rs : Rows) :=
  LocalFrame.read (bytes ns) = some (fields rs) ∧
  ∀ row ∈ rs, ∀ a ∈ row, parse (kind a) (field a) = some a

theorem verify {ns : List Nat} {rs : Rows} (ok : good rs = true) (seen : ns = codes rs) :
    Matched ns rs := by
  have valid := framed ok
  constructor
  · apply LocalFrame.read_iff.mpr
    refine ⟨?_, valid⟩
    rw [seen, bytes, codes, List.map_map, LocalFrame.render]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact LocalWireBytes.recover (LocalFrame.lineBytes (LocalFrame.rowValid valid hr))
  · intro row hr a ha
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok row hr)
    exact typed a (List.all_eq_true.mp h.2 a ha)

theorem exactBytes {ns : List Nat} {rs : Rows} (seen : Matched ns rs) :
    bytes ns = LocalFrame.render (fields rs) := (LocalFrame.read_iff.mp seen.1).1

theorem changed {ns ms : List Nat} {rs : Rows} (seen : Matched ns rs)
    (edit : bytes ms ≠ bytes ns) : ¬ Matched ms rs :=
  fun accepted => edit ((exactBytes accepted).trans (exactBytes seen).symm)

run_cmd do
  checkNativeProofAxioms ``typed
  checkNativeProofAxioms ``framed
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``exactBytes
  checkNativeProofAxioms ``changed

end NativeProof.LocalWire
