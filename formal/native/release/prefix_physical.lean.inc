import PrefixNative
namespace Norito.Release.PrefixPhysical
open Norito.Release.PrefixResult Norito.Release.Utf8Pack MakotoPkg.m_payload
abbrev Heap := Nat → B

/-- The caller's three eight-byte words, in their ABI field order. -/
def record : Answer → BitVec 192
  | none => 0
  | some (v,q) => (1 : W) ++ BitVec.ofNat 64 v ++ BitVec.ofNat 64 q

/-- Each field is stored little endian at its corresponding eight-byte offset. -/
def byte (w : BitVec 192) (i : Nat) : B :=
  let base := if i<8 then 128 else if i<16 then 64 else 0
  (w >>> (base + 8*(i%8))).setWidth 8

/-- The instruction lifter checks every result store and every private stack access.
    Track private bytes separately so the public ABI also covers unrelated addresses. -/
def written (heap privateBytes : Heap) (dst stack size : Nat) (w : BitVec 192) (p : Nat) : B :=
  if dst≤p ∧ p<dst+24 then byte w (p-dst)
  else if stack≤p ∧ p<stack+size then privateBytes p else heap p

theorem destination (heap scratch : Heap) (dst stack size : Nat) (w : BitVec 192) {i : Nat} (hi : i<24) :
    written heap scratch dst stack size w (dst+i)=byte w i := by
  simp [written,show dst+i<dst+24 by omega]

theorem outside (heap scratch : Heap) (dst stack size : Nat) (w : BitVec 192) {p : Nat}
    (output : p<dst ∨ dst+24≤p) (private_ : p<stack ∨ stack+size≤p) :
    written heap scratch dst stack size w p=heap p := by
  simp [written,show ¬ (dst≤p ∧ p<dst+24) by omega,show ¬ (stack≤p ∧ p<stack+size) by omega]

def prefixPost (xs : List B) (p e : Nat) (mode : Bool) : Answer → Prop
  | some (v,q) => q≤e ∧ e≤xs.length ∧ v<2^64 ∧ sf_prefix (source xs) p q mode v
  | none => ¬sf_has_prefix (source xs) p e mode 18446744073709551615 false

theorem result (xs : List B) (p e : Nat) (mode : Bool) :
    prefixPost xs p e mode (PrefixNative.entry xs p e mode) := by
  rw [PrefixNative.entryLink]
  cases h : getPrefix xs p e mode with
  | none => exact rejected xs p e mode h
  | some ans => obtain ⟨v,q⟩ := ans;exact (prefixGraph xs p e v q mode).mp h

theorem returned (heap scratch : Heap) (base cap pos stop dst stack : W) (mode : Bool)
    (inputOutput : base.toNat+cap.toNat≤dst.toNat ∨ dst.toNat+24≤base.toNat)
    (inputPrivate : base.toNat+cap.toNat≤stack.toNat ∨ stack.toNat+16≤base.toNat) :
    let xs := Utf8Complete.memory heap base cap
    let answer := PrefixNative.entry xs pos.toNat stop.toNat mode
    let after := written heap scratch dst.toNat stack.toNat 16 (record answer)
    prefixPost xs pos.toNat stop.toNat mode answer ∧
    (∀ i<24, after (dst.toNat+i)=byte (record answer) i) ∧
    (∀ i<cap.toNat, after (base.toNat+i)=heap (base.toNat+i)) ∧
    ∀ a, (a<dst.toNat ∨ dst.toNat+24≤a) → (a<stack.toNat ∨ stack.toNat+16≤a) → after a=heap a := by
  dsimp only
  exact ⟨result _ _ _ _,fun _ h => destination _ _ _ _ _ _ h,
    fun _ h => outside _ _ _ _ _ _ (by omega) (by omega),fun _ => outside _ _ _ _ _ _⟩

end Norito.Release.PrefixPhysical
