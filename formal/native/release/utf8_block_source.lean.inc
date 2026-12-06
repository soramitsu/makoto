import Utf8BlockWords
import MakotoPkg.Defs
import audit.Norito.Utf8Machine

namespace Norito.Release.Utf8BlockSource

private def val (w : W) : Int := w.toNat
private theorem andVal (x y : W) :
    val (x &&& y) = Makoto.band 64 false (val x) (val y) := by simp [val,Makoto.band,Makoto.ofBits]
private theorem orVal (x y : W) :
    val (x ||| y) = Makoto.bor 64 false (val x) (val y) := by simp [val,Makoto.bor,Makoto.ofBits]
private theorem xorVal (x y : W) :
    val (x ^^^ y) = Makoto.bxor 64 false (val x) (val y) := by simp [val,Makoto.bxor,Makoto.ofBits]
private theorem notVal (x : W) : val (~~~x) = 18446744073709551615 - val x := by
  have bound := x.isLt; simp [val,BitVec.toNat_not]; omega
private theorem addVal (x y : W) : val (x+y) = (val x+val y)%18446744073709551616 := by
  simp [val,BitVec.toNat_add,Int.natCast_emod]
private theorem shlVal (x : W) (i : Nat) : val (x <<< i) = (val x * (2:Int)^i)%18446744073709551616 := by
  simp [val,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Int.natCast_emod]
private theorem shrVal (x : W) (i : Nat) : val (x >>> i) = val x / (2:Int)^i := by
  simp [val,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_ediv]
private theorem zeroVal (x : W) : x = 0 ↔ val x = 0 := by rw [BitVec.toNat_eq]; simp [val]
private theorem ifVal (p : Prop) [Decidable p] (a b : W) : val (if p then a else b) = if p then val a else val b := by split <;> rfl

set_option maxRecDepth 32768 in
theorem signedPacked (w prev : W) : MakotoPkg.m_simdutf8.sf_block_ok w.toNat prev.toNat ↔ packed w prev := by
  unfold packed mask
  simp only [ne_eq,zeroVal,ifVal,andVal,orVal,xorVal,notVal,addVal,shlVal,shrVal]
  rfl

def history (w : W) : Makoto.Utf8.History := ⟨(byte w 7).toNat,(byte w 6).toNat,(byte w 5).toNat⟩
def lanes (w : W) : List (Fin 256) := (bytes w).map BitVec.toFin

private theorem laneBridge (one two three b : B) :
    Makoto.Utf8.lane ⟨one.toNat,two.toNat,three.toNat⟩ b.toNat ↔ bLane one two three b := by
  simp only [Makoto.Utf8.lane,Makoto.Utf8.needed,Makoto.Utf8.restricted,bLane,BitVec.toNat_eq]
  rfl

theorem converted (xs : List B) (one two three : B) :
    Norito.Utf8Machine.steps Makoto.Utf8.lane ⟨one.toNat,two.toNat,three.toNat⟩ (xs.map BitVec.toFin) ↔
    laneList one two three xs := by
  induction xs generalizing one two three with
  | nil => rfl
  | cons b bs ih =>
    change (Makoto.Utf8.lane _ b.toNat ∧ _) ↔ bLane _ _ _ _ ∧ _
    exact and_congr (laneBridge _ _ _ _) (ih b one two)

theorem block (w prev : W) (prior : (prev >>> 56).toNat ≤ 244) :
    MakotoPkg.m_simdutf8.sf_block_ok w.toNat prev.toNat ↔
    Norito.Utf8Machine.steps Makoto.Utf8.lane (history prev) (lanes w) := by
  have narrow : byte prev 7 ≤ 244 := by
    change ((prev >>> 56).setWidth 8).toNat ≤ 244
    rw [BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) prior
  exact (signedPacked w prev).trans ((packedLanes w prev narrow).trans (converted _ _ _ _).symm)
open Lean in
run_cmd do
  let allowed := #[`propext,`Classical.choice,`Quot.sound] ++ (← collectAxioms ``packedLanes)
  for ax in ← collectAxioms ``block do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
#print axioms block
end Norito.Release.Utf8BlockSource
