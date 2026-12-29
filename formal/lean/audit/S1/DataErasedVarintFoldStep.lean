import DataErasedVarintDown

/-! Exact low digit and multiplication threshold for the fold. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8192
attribute [local instance] wire

abbrev radix := Term.int 128
abbrev maximum := Term.int 18446744073709551615
def modulo (n : Term) := Term.bin .mod n radix
def high (v : Nat → Term) := Scan.test (v 16) (.bin .gt (v 6) (.int 144115188075855871))
def overflow (v : Nat → Term) :=
  Term.bin .ge (sum v 11) (Little.mul radix (.int 144115188075855872))
def digit (v : Nat → Term) := (lowTerm (v 13)).eq (v 15)
def lowBit (v : Nat → Term) := lowTerm (Little.get (v 0) (v 11))
def lowAt (v : Nat → Term) :=
  let next := read0 (v 0) (plus (v 11) 1) (endAt v)
  (sum v 11).eq (Little.add (lowBit v) (Little.mul radix next))

def unpacked (v : Nat → Term) :=
  [(v 6).eq (sum v 7),(v 12).eq (v 11),(v 13).eq (Little.get (v 0) (v 12)),
    digit v,lowAt v] ++ changed v

def data (v : Nat → Term) := (v 14).eq (modulo (v 13))
def assign (v : Nat → Term) := (v 15).eq (v 14)
def product (v : Nat → Term) := Little.mul (v 6) radix
def raised (v : Nat → Term) := Little.add (v 17) (v 15)
def success (v : Nat → Term) := [high v,Scan.no (v 16),Little.word (v 6)]

theorem mod128 {x : Int} (lo : 0 ≤ x) (hi : x ≤ 255) :
    low (.int x) = .int (x % 128) := by
  rw [low,Image.numInt]
  split <;> congr 1 <;> omega

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem decoded (facts : ∀ t ∈ unpacked v, t.holds p ρ) :
    ((v 15).val p ρ).num + 128 * ((v 6).val p ρ).num =
      eval ((v 0).val p ρ).children ((v 11).val p ρ).num ((endAt v).val p ρ).num 0 := by
  simp only [unpacked,List.forall_mem_append] at facts
  obtain ⟨read,step⟩ := facts
  have succ := (decrease step).next
  simp [digit,lowAt,lowBit,sum,valRead,lowTermVal,plus,Little.add,
    Little.mul,numeric,radix] at read
  grind only [Image.numInt]

theorem safe (facts : ∀ t ∈ success v, t.holds p ρ) :
    0 ≤ ((v 6).val p ρ).num ∧ ((v 6).val p ρ).num ≤ 144115188075855871 := by
  simp [success,high,Scan.test,Scan.no,Term.no,Little.word,Little.unsigned] at facts
  obtain ⟨test,off,lo,_⟩ := facts
  have h := Scan.reject.mp (test.symm.trans off)
  omega

def stepRules (v : Nat → Term) : List Rule :=
  let update := [(v 17).eq (product v),(v 18).eq (raised v),(v 19).eq (v 18)]
  [⟨⟨[],radix.ne (.int 0),[]⟩,by intro p ρ _ _; simp [radix,Image.int]⟩,
   ⟨⟨[Encode.octet (v 14)],Little.word (v 14),[]⟩,by
     intro p ρ _ facts
     simp [Encode.octet,Little.unsigned] at facts
     simp [Little.word,Little.unsigned]; omega⟩,
   ⟨⟨[Encode.octet (v 13),data v,assign v],digit v,[v 13]⟩,by
     intro p ρ typed facts
     obtain ⟨x,int⟩ := typed (v 13) (.head _)
     simp [Encode.octet,Little.unsigned,data,modulo,assign,int,radix,numeric] at facts
     simp [digit,lowTermVal,int,mod128 facts.1.1 facts.1.2,facts.2.2,facts.2.1]⟩,
   ⟨⟨changed v,lowAt v,[]⟩,by
     intro p ρ _ facts
     obtain ⟨pos,lo,succ,_,_,hi,fits⟩ := decrease facts
     simp only [lowAt,lowBit,sum,Term.holdsEq,valRead,lowTermVal,atIndex,plus,
       Little.add,Little.mul,radix,Term.valInt,Term.valBin,Image.numInt,numeric]
     exact congrArg Image.int (next (Int.le_trans pos lo) (by omega) fits)⟩,
   ⟨⟨success v,Little.word (product v),[]⟩,by
     intro p ρ _ facts
     have h := safe facts
     simp [Little.word,Little.unsigned,product,Little.mul,radix,numeric]; omega⟩,
   ⟨⟨[(v 17).eq (product v),data v,assign v] ++ success v,Little.word (raised v),[]⟩,by
     intro p ρ _ facts
     obtain ⟨r,more⟩ := List.forall_mem_append.mp facts
     have h := safe more
     simp [data,assign,product,modulo,Little.mul,radix,numeric] at r
     simp [Little.word,Little.unsigned,raised,Little.add,numeric,r.1,r.2.2,r.2.1]
     omega⟩,
   ⟨⟨update ++ unpacked v,(v 19).eq (sum v 11),[]⟩,by
     intro p ρ _ facts
     obtain ⟨r,more⟩ := List.forall_mem_append.mp facts
     have h := decoded more
     simp [update,product,raised,Little.mul,Little.add,radix,numeric] at r
     rw [Term.holdsEq,sum,valRead,r.2.2,r.2.1,r.1,Image.numInt]
     congr 1; omega⟩,
   ⟨⟨[high v,Scan.yes (v 16),Little.word (v 15)] ++ unpacked v,overflow v,[]⟩,by
     intro p ρ _ facts
     obtain ⟨r,more⟩ := List.forall_mem_append.mp facts
     have h := decoded more
     simp [high,Scan.yes,Term.yes,Scan.test,Little.word,Little.unsigned] at r
     have over := Scan.decision.mp (r.1.symm.trans r.2.1)
     simp [overflow,sum,valRead,Little.mul,radix,numeric]; omega⟩]

#print axioms mod128
#print axioms decoded
#print axioms stepRules
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
