import PrefixString
import LengthSigned

namespace Norito.Release.LengthReaders
open PrefixPhysical PrefixString Utf8Pack Utf8Complete MakotoPkg.m_payload

inductive Kind | length | count

MACHINE_MODES

def mode : Kind → Fin 3 → Bool
  | .length, l => lengthMode l
  | .count, l => countMode l

def post : Kind → List Int → Int → Int → Int → Int → Fin 3 → Bool → Prop
  | .length => LengthSigned.lengthPost
  | .count => LengthSigned.countPost

theorem signed (xs : List B) (p e : Nat) (k : Kind) (l : Fin 3) :
    let answer := PrefixNative.entry xs p e (mode k l)
    post k (source xs) p e (first answer) (second answer) l answer.isSome := by
  have h := privateSigned xs p e (mode k l)
  dsimp only at h ⊢
  have bounds : ∀ a b : Int, a<b → a≤b := by omega
  cases k <;> rcases l with ⟨lt,rank⟩
  all_goals rcases (show lt=0 ∨ lt=1 ∨ lt=2 by omega) with eq|eq|eq
  all_goals subst lt
  all_goals
    simp only [mode,lengthMode,countMode,post] at h ⊢
    unfold StringSigned.prefixPost at h
    first | unfold LengthSigned.lengthPost | unfold LengthSigned.countPost
    split at h <;> simp_all

/-- Incoming X8 and the live caller registers pass through the tail branch to get_prefix.
    A mapped, nonwrapping input, result and private stack are distinct ABI loans. -/
structure Domain (base cap dst stack : W) : Prop where
  mapped : base.toNat+cap.toNat < 2^64 ∧ dst.toNat+24 < 2^64 ∧ stack.toNat+16 < 2^64
  inputOutput : base.toNat+cap.toNat≤dst.toNat ∨ dst.toNat+24≤base.toNat
  inputPrivate : base.toNat+cap.toNat≤stack.toNat ∨ stack.toNat+16≤base.toNat
  outputPrivate : dst.toNat+24≤stack.toNat ∨ stack.toNat+16≤dst.toNat

theorem verified (heap scratch : Heap) (base cap pos stop dst stack : W) (l : Fin 3) (k : Kind)
    (mem : Domain base cap dst stack) :
    let xs := memory heap base cap
    let answer := PrefixNative.entry xs pos.toNat stop.toNat (mode k l)
    let after := written heap scratch dst.toNat stack.toNat 16 (record answer)
    post k (source xs) pos.toNat stop.toNat (first answer) (second answer) l answer.isSome ∧
    (∀ i<24, after (dst.toNat+i)=byte (record answer) i) ∧
    (∀ i<cap.toNat, after (base.toNat+i)=heap (base.toNat+i)) ∧
    ∀ p, (p<dst.toNat ∨ dst.toNat+24≤p) → (p<stack.toNat ∨ stack.toNat+16≤p) → after p=heap p :=
  ⟨signed _ _ _ k l,(returned heap scratch base cap pos stop dst stack (mode k l) mem.inputOutput mem.inputPrivate).2⟩

#print axioms verified
open Lean in
run_cmd do
  let fixed ← collectAxioms ``PrefixImage.releaseFixedValue
  for ax in ← collectAxioms ``verified do
    unless fixed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.LengthReaders
