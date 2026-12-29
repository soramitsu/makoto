import DataErasedLittleRules

/-! The quantified comparison and all three instantiated lemma laws. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

attribute [local instance] words

def overlap (v : Nat → Term) : List Term :=
  [word (v 1),room (v 0) (v 1) 8] ++ firstHalf v ++ firstSize v ++ secondSize v ++
  [(v 12).eq (v 9),wrote (v 9) (v 14) (v 11) (v 13)]

abbrev le0 (s a b : Term) := read s a b (.int 0)

def frameClaim (v : Nat → Term) :=
  (le0 (v 12) (v 1) (v 11)).eq (le0 (v 15) (v 1) (v 11))

def splitClaim (v : Nat → Term) :=
  let a := v 1
  let r := v 15
  (le0 r a (plus a 8)).eq
    (add (le0 r a (plus a 4)) (mul radix (le0 r (plus a 4) (plus a 8))))

def bothWrites (v : Nat → Term) :=
  (wrote (v 0) (v 12) (v 1) (v 11)).and (wrote (v 12) (v 15) (v 11) (v 17))

def common (v : Nat → Term) : Rule :=
  ⟨⟨window v :: overlap v,(get (v 12) (v 18)).eq (get (v 15) (v 18)),[]⟩,by
    intro p ρ _ facts
    simp [window,overlap,word,unsigned,room,plus,add,numeric,firstHalf,firstSize,secondSize,
      wroteHolds] at facts
    obtain ⟨limits,pos,space,mid,_,_,_,_,_,last,old,write⟩ := facts
    rw [Term.holdsEq,byte,byte,last,old]
    apply Eq.symm
    apply write.2
    all_goals grind only [Image.numInt]⟩

def framed (v : Nat → Term) : Rule :=
  ⟨⟨overlap v,frameClaim v,[]⟩,by
    intro p ρ _ facts
    simp [overlap,word,unsigned,room,plus,add,numeric,firstHalf,firstSize,secondSize,
      wroteHolds] at facts
    obtain ⟨pos,space,mid,_,_,_,_,_,last,old,write⟩ := facts
    rw [frameClaim,Term.holdsEq,readInt,readInt,last,old]
    congr 1
    apply frame
    · exact pos.1
    · grind only [Image.numInt]
    · grind only [Image.numInt]
    intro i low high
    exact (write.2 i (by omega) (by grind only [Image.numInt]) (.inl high)).symm⟩

def splitLaw (v : Nat → Term) : Rule :=
  ⟨⟨[word (v 1),room (v 0) (v 1) 8] ++ firstSize v ++ secondSize v,splitClaim v,[]⟩,by
    intro p ρ _ facts
    simp [word,unsigned,room,firstSize,secondSize,plus,add,numeric] at facts
    simp [splitClaim,le0,readInt,plus,add,mul,radix,numeric]
    exact eight facts.1.1 (by grind only [Image.numInt])⟩

def pieces (v : Nat → Term) : List Term :=
  [(v 10).eq (v 7),(v 11).eq (v 10),(v 16).eq (v 13),(v 17).eq (v 16),
    (v 9).eq (v 8),(v 12).eq (v 9),(v 15).eq (v 14),
    wrote (v 0) (v 8) (v 1) (v 7),wrote (v 9) (v 14) (v 11) (v 13)]

def writesChecked (v : Nat → Term) : Rule :=
  ⟨⟨pieces v,bothWrites v,[]⟩,by
    intro p ρ _ facts
    simp [pieces,wroteHolds] at facts
    simp [bothWrites,wroteHolds]
    grind only⟩

def transit (v : Nat → Term) : Rule :=
  ⟨⟨pieces v ++ firstHalf v ++ secondHalf v,wrote (v 0) (v 15) (v 1) (v 17),[]⟩,by
    intro p ρ _ facts
    simp [pieces,wroteHolds,firstHalf,secondHalf,plus,add,numeric] at facts
    rw [wroteHolds]
    apply adjacent (b := ((v 11).val p ρ).num) (r := ((v 12).val p ρ).children)
    all_goals grind only [Image.numInt]⟩

def finalValue (v : Nat → Term) : Rule :=
  let laws := [frameClaim v,splitClaim v,decomposition v]
  let values := [(le0 (v 8) (v 1) (v 7)).eq (v 4),(le0 (v 14) (v 11) (v 13)).eq (v 6)]
  let moved := [(v 9).eq (v 8),(v 12).eq (v 9),(v 15).eq (v 14)]
  ⟨⟨laws ++ values ++ moved ++ firstHalf v ++ secondHalf v,(le0 (v 15) (v 1) (v 17)).eq (v 2),[]⟩,by
    intro p ρ _ facts
    simp [laws,frameClaim,splitClaim,decomposition,values,moved,le0,readInt,firstHalf,secondHalf,
      plus,add,mul,radix,numeric] at facts
    rw [Term.holdsEq,readInt]
    grind only [Image.numInt]⟩

def rules (v : Nat → Term) : List Rule :=
  splitWord v ++ lengths v ++ [common v,framed v,splitLaw v,writesChecked v,transit v,finalValue v]

theorem covers {p : Program} {g : Obligation}
    (yes : (rules (Interleaved.Table.Shapes.slot g)).any (fun r => r.val.applies g) = true) :
    g.Valid p := selected yes

#print axioms covers
end Makoto.S1.Raw.Full.Goal.Erased.Little
