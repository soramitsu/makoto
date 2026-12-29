import DataErasedVarintDecoder

/-! Quotient/remainder and the two algebraic laws at each put_varint write. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 8192
attribute [local instance] wire

variable {s r : Bytes} {a k t x : Int}

theorem width_step (lo : 128 ≤ x) (hi : x ≤ 18446744073709551615) :
    width x = 1 + width (x/128) := by
  unfold width
  repeat' first | omega | split

theorem snoc {a : Int} (start : 0 ≤ a) (range : a ≤ k) (room : k < s.length) :
    eval s a (k+1) t = eval s a k ((low (cell s k)).num + 128*t) := by
  by_cases done : a = k
  · subst a
    rw [eval,if_neg (by omega),if_neg (by omega),eval,if_pos (by omega),
      eval,if_pos (by omega)]
  rw [eval,if_neg (by omega),if_neg (by omega),
    eval.eq_1 s a k,if_neg (by omega),if_neg (by omega)]
  rw [snoc (a := a+1) (by omega) (by omega) room]
termination_by (k-a).toNat
decreasing_by omega

def quotient (t : Term) := Term.bin .div t Fold.radix
def guard (v : Nat → Term) := Scan.test (v 8) (.bin .ge (v 7) Fold.radix)
def more (v : Nat → Term) := [guard v,Scan.yes (v 8),Little.word (v 7)]
def done (v : Nat → Term) := [guard v,Scan.no (v 8),Little.word (v 7)]
def lenStep (v : Nat → Term) := (size (v 7)).eq (Little.add (.int 1) (size (quotient (v 7))))
def byteVal (v : Nat → Term) := (v 10).eq (Fold.modulo (v 7))
def digit (v : Nat → Term) := [(v 11).eq (v 10),byteVal v]
def decompose (v : Nat → Term) :=
  (Little.add (v 11) (Little.mul Fold.radix (quotient (v 7)))).eq (v 7)
def after (v : Nat → Term) := [(v 15).eq (quotient (v 7)),(v 16).eq (v 15)]

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem high (facts : ∀ t ∈ more v, t.holds p ρ) :
    128 ≤ ((v 7).val p ρ).num ∧ ((v 7).val p ρ).num ≤ 18446744073709551615 := by
  simp [more,guard,Scan.test,Scan.yes,Term.yes,Fold.radix,Little.word,Little.unsigned] at facts
  exact ⟨Scan.decision.mp (facts.1.symm.trans facts.2.1),facts.2.2.2⟩

theorem small (facts : ∀ t ∈ done v, t.holds p ρ) :
    0 ≤ ((v 7).val p ρ).num ∧ ((v 7).val p ρ).num < 128 := by
  simp [done,guard,Scan.test,Scan.no,Term.no,Fold.radix,Little.word,Little.unsigned] at facts
  exact ⟨facts.2.2.1,Int.lt_of_not_ge (Scan.reject.mp (facts.1.symm.trans facts.2.1))⟩

def arithmetic (v : Nat → Term) : List Rule :=
  let less := ((Term.int 0).le (v 7)).and ((v 16).lt (v 7))
  [⟨⟨more v,Fold.radix.le (v 7),[]⟩,by
    intro p ρ _ facts; exact (high facts).1⟩,
   ⟨⟨more v,lenStep v,[]⟩,by
     intro p ρ _ facts
     rw [lenStep,Term.holdsEq,valSize,Little.add,Term.valBin,valSize]
     exact congrArg Image.int (width_step (high facts).1 (high facts).2)⟩,
   ⟨⟨[],Fold.radix.ne (.int 0),[]⟩,by intro p ρ _ _;simp [Fold.radix,Image.int]⟩,
   ⟨⟨[byteVal v],Encode.octet (v 10),[]⟩,by
     intro p ρ _ facts
     simp [byteVal,Fold.modulo,Fold.radix,numeric] at facts
     simp [Encode.octet,Little.unsigned,facts];omega⟩,
   ⟨⟨digit v,Encode.octet (plus (v 11) 128),[]⟩,by
     intro p ρ _ facts
     simp [digit,byteVal,Fold.modulo,Fold.radix,numeric] at facts
     simp [Encode.octet,Little.unsigned,facts.1,facts.2,plus,Little.add,numeric];omega⟩,
   ⟨⟨digit v,decompose v,[v 7]⟩,by
     intro p ρ typed facts
     obtain ⟨x,h⟩ := typed _ (.head _)
     simp [digit,byteVal,Fold.modulo,Fold.radix,numeric] at facts
     simp [decompose,quotient,Little.mul,Little.add,Fold.radix,numeric,facts.1,facts.2,h]
     omega⟩,
   ⟨⟨done v,Encode.octet (v 7),[]⟩,by
     intro p ρ _ facts
     have h := small facts
     simp [Encode.octet,Little.unsigned];omega⟩,
   ⟨⟨more v ++ after v,less,[]⟩,by
     intro p ρ _ facts
     obtain ⟨pass,dropped⟩ := List.forall_mem_append.mp facts
     have h := high pass
     simp [after,quotient,Fold.radix,numeric] at dropped
     simp [less,dropped.2,dropped.1];omega⟩]

#print axioms width_step
#print axioms snoc
#print axioms arithmetic
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
