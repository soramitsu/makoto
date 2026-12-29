import DataErasedVarintVerify

/-! A field key has the same encoded length for every legal wire type.
    The call to put_varint therefore meets its precondition. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Encode
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 8192
attribute [local instance] wire

theorem lowBits {n w : Int} (lo : 0 ≤ w) (hi : w < 8) :
    width (n*8+w) = width (n*8) := by
  unfold width
  repeat' first | omega | split

abbrev octet (t : Term) := Little.unsigned t 255
abbrev keyVal := binary 10

theorem keyEval {p : Program} {ρ : Valuation} {n w : Term} :
    (keyVal n w).val p ρ = .int ((n.val p ρ).num*8+(w.val p ρ).num) := rfl

def legal (v : Nat → Term) := (number (v 2)).and ((v 3).lt (.int 8))
def keyWidth (v : Nat → Term) := (size (keyVal (v 2) (v 3))).eq (keySize (v 2))
def bits (v : Nat → Term) :=
  [(v 4).eq (v 2),(v 5).eq (Little.mul (v 4) (.int 8)),(v 6).eq (v 3)]
def combined (v : Nat → Term) := (v 7).eq (Little.add (v 5) (v 6)) :: bits v

def argumentRules (v : Nat → Term) : List Rule :=
  let pre := [legal v,octet (v 3)]
  let fits := (Little.add (v 1) (keySize (v 2))).le (.len (v 0))
  [⟨⟨[legal v],((v 2).le (.int 536870911)).and ((v 3).lt (.int 8)),[]⟩,by
    intro p ρ _ facts
    simp [legal,number] at facts
    exact ⟨facts.1.2,facts.2⟩⟩,
   ⟨⟨pre,keyWidth v,[]⟩,by
     intro p ρ _ facts
     simp [pre,legal,octet,Little.unsigned] at facts
     rw [keyWidth,Term.holdsEq,valSize,keyEval,Image.numInt,valKeySize,lowBits facts.2.1 facts.1.2]⟩,
   ⟨⟨[legal v],Little.word (v 2),[]⟩,by
     intro p ρ _ facts
     simp [legal,number] at facts
     simp [Little.word,Little.unsigned]; omega⟩,
   ⟨⟨[legal v,(v 4).eq (v 2)],Little.word (Little.mul (v 4) (.int 8)),[]⟩,by
     intro p ρ _ facts
     simp [legal,number] at facts
     simp [Little.word,Little.unsigned,Little.mul,numeric,facts.2]; omega⟩,
   ⟨⟨[octet (v 3)],Little.word (v 3),[]⟩,by
     intro p ρ _ facts
     simp [octet,Little.unsigned] at facts
     simp [Little.word,Little.unsigned]; omega⟩,
   ⟨⟨pre ++ bits v,Little.word (Little.add (v 5) (v 6)),[]⟩,by
     intro p ρ _ facts
     simp [pre,legal,octet,Little.unsigned,number,bits,Little.mul,numeric] at facts
     simp [Little.word,Little.unsigned,Little.add,numeric]
     grind only [Image.numInt]⟩,
   ⟨⟨fits :: keyWidth v :: combined v,(Little.add (v 1) (size (v 7))).le (.len (v 0)),[]⟩,by
     intro p ρ _ facts
     simp [fits,keyWidth,valSize,valKeySize,keyEval,combined,bits,Little.add,Little.mul,numeric] at facts
     simp [valSize,Little.add,numeric]
     grind only [Image.numInt]⟩]

def postRules (v : Nat → Term) : List Rule :=
  let moved := [(v 10).eq (v 9),(v 11).eq (v 8)]
  let finish := (v 8).eq (Little.add (v 1) (size (v 7)))
  [⟨⟨finish :: keyWidth v :: (combined v ++ moved),(v 11).eq (Little.add (v 1) (keySize (v 2))),[]⟩,by
      intro p ρ _ facts
      simp [finish,keyWidth,combined,moved,bits,valSize,valKeySize,keyEval,Little.add,Little.mul,numeric] at facts
      simp [Little.add,numeric,valKeySize]
      grind only [Image.numInt]⟩,
   ⟨⟨(v 1).lt (v 8) :: moved,(v 1).lt (v 11),[]⟩,by
     intro p ρ _ facts
     simp [moved] at facts; simp [facts.2.2,facts.1]⟩,
   ⟨⟨shape (v 9) (v 1) (v 8) :: moved,shape (v 10) (v 1) (v 11),[]⟩,by
     intro p ρ _ facts
     simp [moved,holdsShape] at facts; simp [holdsShape,facts.2.1,facts.2.2,facts.1]⟩,
   ⟨⟨minimal (v 9) (v 1) (v 8) :: moved,minimal (v 10) (v 1) (v 11),[]⟩,by
     intro p ρ _ facts
     simp [moved,holdsMinimal] at facts; simp [holdsMinimal,facts.2.1,facts.2.2,facts.1]⟩,
   ⟨⟨(read0 (v 9) (v 1) (v 8)).eq (v 7) :: (combined v ++ moved),
      (read0 (v 10) (v 1) (v 11)).eq (keyVal (v 2) (v 3)),[]⟩,by
     intro p ρ _ facts
     simp [combined,moved,bits,valRead,Little.add,Little.mul,numeric] at facts
     simp [valRead,keyEval]
     grind only [Image.numInt]⟩,
   ⟨⟨wrote (v 0) (v 9) (v 1) (v 8) :: moved,wrote (v 0) (v 10) (v 1) (v 11),[]⟩,by
     intro p ρ _ facts
     simp [moved,holdsWrote] at facts; simp [holdsWrote,facts.2.1,facts.2.2,facts.1]⟩]

#print axioms lowBits
#print axioms argumentRules
#print axioms postRules
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Encode
