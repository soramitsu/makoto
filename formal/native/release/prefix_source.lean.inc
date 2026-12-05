import PrefixResult
set_option linter.unusedSimpArgs false
namespace Norito.Release.PrefixResult
open Norito.Release.Utf8Pack MakotoPkg.m_payload

def rd (xs : List B) (p : Nat) := (read xs p).toNat
private theorem byteLt (xs : List B) (p : Nat) : rd xs p<256 := (read xs p).isLt

private theorem varStep (xs : List B) (p v : Nat) :
    sf_var_bytes (source xs) p v ↔ p<xs.length ∧
      (if v<128 then rd xs p=v else rd xs p=128+v%128 ∧ sf_var_bytes (source xs) (p+1 : Nat) (v/128 : Nat)) := by
  classical
  rw [sf_var_bytes.eq_def,dif_pos ⟨bounded _,by omega⟩]
  dsimp only
  have next : (p : Int)+1 = ((p+1 : Nat) : Int) := by omega
  have div : (v : Int)/128 = ((v/128 : Nat) : Int) := (Int.natCast_ediv ..).symm
  have rem : (v : Int)%128 = ((v%128 : Nat) : Int) := (Int.natCast_emod ..).symm
  simp only [len,atSource,dite_eq_ite,show (0:Int)≤p by omega,if_true,next,div,rem]
  by_cases within : p<xs.length
  · rw [if_pos (show (p:Int)<xs.length by omega)]
    simp only [within,true_and,rd]
    by_cases short : v<128
    · rw [if_pos (show (v:Int)<128 by omega),if_pos short];omega
    · rw [if_neg (show ¬(v:Int)<128 by omega),if_neg short]
      by_cases head : (read xs p).toNat = 128+v%128
      · rw [if_pos (by omega)];simp [head]
      · rw [if_neg (by omega)];simp [head]
  · rw [if_neg (show ¬(p:Int)<xs.length by omega)];simp [within]

private theorem width (v : Nat) : sf_groups v =
    (if v<128 then 1 else 1+sf_groups (v/128 : Nat)) := by
  rw [sf_groups.eq_def,dif_pos (by omega)]
  by_cases small : v<128
  · rw [dif_pos (show (v:Int)<128 by omega),if_pos small]
  · rw [dif_neg (show ¬(v:Int)<128 by omega),if_neg small];congr 2

theorem codeSigned (xs : List B) {p v n : Nat} (code : Code (rd xs) p v n)
    (fits : p+n≤xs.length) : sf_var_bytes (source xs) p v ∧ sf_groups v=(n:Int) := by
  induction code with
  | @last p small =>
    exact ⟨(varStep _ _ _).mpr ⟨by omega,by simp [small]⟩,by simp [width _ ,small]⟩
  | @more p v n marker positive _ ih =>
    obtain ⟨encoded,w⟩ := ih (by omega)
    let b := rd xs p
    have bound := byteLt xs p
    have has : ¬ b%128+128*v<128 := by omega
    have q : (b%128+128*v)/128=v := by omega
    have m : b=128+(b%128+128*v)%128 := by dsimp [b];omega
    change sf_var_bytes (source xs) p (b%128+128*v : Nat) ∧ sf_groups (b%128+128*v : Nat) = _
    refine ⟨(varStep _ _ _).mpr ⟨by omega,by simpa only [has,if_false,q] using And.intro m encoded⟩,?_⟩
    rw [width,if_neg has,q,w];omega

theorem signedCode (xs : List B) (p v : Nat) (encoded : sf_var_bytes (source xs) p v) :
    ∃ n, Code (rd xs) p v n ∧ sf_groups v=(n:Int) := by
  induction v using Nat.strongRecOn generalizing p with
  | ind v ih =>
    obtain ⟨_,step⟩ := (varStep _ _ _).mp encoded
    by_cases small : v<128
    · rw [if_pos small] at step
      exact ⟨1,step ▸ Code.last (p:=p) (by omega),by rw [width,if_pos small];rfl⟩
    · rw [if_neg small] at step
      obtain ⟨w,c,len⟩ := ih (v/128) (by omega) (p+1) step.2
      have joined : (rd xs p)%128+128*(v/128)=v := by omega
      exact ⟨w+1,joined ▸ Code.more (by omega) (by omega) c,by rw [width,if_neg small,len];omega⟩

def little (xs : List B) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rd xs p + 256*little xs (p+1) n

theorem littleBound (xs : List B) (p n : Nat) : little xs p n < 256^n := by
  induction n generalizing p with
  | zero => simp [little]
  | succ n ih =>
    rw [little,Nat.pow_succ]
    have b := byteLt xs p
    have v := ih (p+1)
    omega

theorem packedLittle (xs : List B) (p n : Nat) (small : n≤8) :
    (pack xs p n).toNat = little xs p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [pack,little]
    have lim := littleBound xs (p+1) n
    have bound : 256^n ≤ 256^7 := Nat.pow_le_pow_right (by decide) (by omega)
    have smallB := byteLt xs p
    simp only [push,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_setWidth_of_le (by decide : 8≤64),ih _ (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_comm _ (2^8),← Nat.two_pow_add_eq_or_of_lt (i:=8) (b:= (read xs p).toNat) smallB]
    unfold rd;omega

theorem littleSource (xs : List B) (p n : Nat) (fit : p+n≤xs.length) :
    sf_le_value (source xs) p n=(little xs p n : Int) := by
  induction n generalizing p with
  | zero =>
    rw [sf_le_value.eq_def,dif_pos ⟨bounded _,by rw [len];omega⟩,dif_pos (by omega)];rfl
  | succ n ih =>
    rw [sf_le_value.eq_def,dif_pos ⟨bounded _,by rw [len];omega⟩,dif_neg (by omega)]
    rw [show ((n+1 : Nat):Int)-1=(n : Int) by omega,show (p : Int)+1=((p+1 : Nat):Int) by omega,
      ih (p+1) (by omega),atSource];simp [little,rd]

end Norito.Release.PrefixResult
