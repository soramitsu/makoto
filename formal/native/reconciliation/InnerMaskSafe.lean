import InnerMaskPaths

namespace NiuePay.InnerMasks
open ExecutionReplies ExecutionWrites InnerPaths InnerRequests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def flag (word i : Nat) := word / 2^i % 2

def Guarded (d : Decoder) :=
  match d.mode with
  | .sliced => True
  | .logical => ∃ f, (InnerPaths.e1548,f) ∈ d.prior
  | .bitfield => ∃ f, (InnerPaths.e1737,f) ∈ d.prior

variable {σ : Type} {m : Machine σ} {s : Store σ}

theorem absent (ps : List (Expr × Fault)) (clear : guardFault m s ps = none)
    (q : Expr) (f : Fault) (mem : (q,f) ∈ ps) : holds m s false q = false := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    obtain ⟨t,g⟩ := a
    rw [guardFault] at clear
    split at clear
    · contradiction
    · rename_i off
      rcases List.mem_cons.mp mem with e|rest
      · cases e; exact Bool.eq_false_iff.mpr off
      · exact ih clear rest

theorem guard (d : Decoder) (g : Guarded d) (clear : guardFault m s d.prior = none)
    (direct : d.mode ≠ .sliced) (small : flag m.lengths.word 31 = 0) :
    flag m.lengths.word 22 = 0 := by
  unfold flag at *
  by_cases h : m.lengths.word / 2^22 % 2 = 0
  · exact h
  · have one : m.lengths.word / 2^22 % 2 = 1 := by omega
    unfold Guarded at g
    split at g
    · contradiction
    · obtain ⟨f,mem⟩ := g
      have no := absent _ clear _ f mem
      simp [holds,InnerPaths.e1548,InnerPaths.e1539,InnerPaths.e1538,
        InnerPaths.e1547,InnerPaths.e21,InnerPaths.e55,
         eval,InnerPaths.frame,ExecutionOperands.slice,BitVec.toNat_ofNat,binary,test,bit,
        show m.lengths.word / 2147483648 % 2 = 0 from small,
        show m.lengths.word / 4194304 % 2 = 1 from one] at no
    · obtain ⟨f,mem⟩ := g
      have no := absent _ clear _ f mem
      simp [holds,InnerPaths.e1539,InnerPaths.e1538,
        InnerPaths.e1547,InnerPaths.e21,InnerPaths.e55,InnerPaths.e1737,InnerPaths.e1736,
        InnerPaths.e1734,eval,InnerPaths.frame,ExecutionOperands.slice,BitVec.toNat_ofNat,binary,test,bit,
        show m.lengths.word / 2147483648 % 2 = 0 from small,
        show m.lengths.word / 4194304 % 2 = 1 from one] at no

def Legal : List Int → Prop
  | [n,s,r,i,w] =>
    n.toNat < 2 ∧ s.toNat < 64 ∧ r.toNat < 64 ∧ (i = 0 ∨ i = 1) ∧
    (w.toNat = 32 ∨ w.toNat = 64) ∧ (w.toNat = 32 → n.toNat = 0)
  | _ => False

theorem legal (d : Decoder) (g : Guarded d) (clear : guardFault m s d.prior = none) :
    Legal (args d.mode m.lengths.word) := by
  have ok := guard d g clear
  have casesFlag : flag m.lengths.word 31 = 0 ∨ flag m.lengths.word 31 = 1 := by
    unfold flag; omega
  cases h : d.mode with
  | sliced =>
    simp [Legal,args,terms,eval,packed,ExecutionOperands.slice,BitVec.toNat_ofNat] <;> omega
  | logical | bitfield =>
    rw [h] at ok
    have good := ok (by decide)
    unfold flag at good casesFlag
    rcases casesFlag with eq|eq
    · have zero := good eq
      simp [Legal,args,terms,direct,eval,dataSize,ExecutionOperands.slice,BitVec.toNat_ofNat,
        binary,bit,test,show m.lengths.word / 2147483648 % 2 = 0 from eq,
        show m.lengths.word / 4194304 % 2 = 0 from zero] <;> omega
    · simp [Legal,args,terms,direct,eval,dataSize,ExecutionOperands.slice,BitVec.toNat_ofNat,
        binary,bit,test,show m.lengths.word / 2147483648 % 2 = 1 from eq] <;> omega

theorem fits (n v width : Nat) (a : n < 2) (w : width = 32 ∨ width = 64)
    (small : width = 32 → n = 0) : 2^Nat.log2 (64*n+63-v) ≤ width := by
  have less (k : Nat) (bound : 64*n+63-v < 2^(k+1)) : 2^Nat.log2 (64*n+63-v) ≤ 2^k := by
    by_cases z : 64*n+63-v = 0
    · rw [z]
      exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.pow_le_pow_right (by decide) (by
        have := (Nat.log2_lt z).mpr bound
        omega)
  rcases w with w|w
  · have eq := small w
    subst width
    exact less 5 (by omega)
  · subst width
    exact less 6 (by omega)

theorem no_assert (xs : List Int) (good : Legal xs) : sourceValue xs ≠ .error wrongWidth := by
  unfold Legal at good
  split at good
  · rename_i n v r i width
    obtain ⟨a,_,_,_,w,small⟩ := good
    have lim := fits _ v.toNat _ a w small
    simp only [sourceValue,sail]
    split
    · simp [noLength,wrongWidth]
    · rw [if_neg (Nat.not_lt.mpr lim)]
      split <;> simp [allOnes,wrongWidth]
  · contradiction

#print axioms absent
#print axioms guard
#print axioms legal
#print axioms fits
#print axioms no_assert
end NiuePay.InnerMasks
