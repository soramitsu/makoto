import DataErasedVarintWrite

/-! Instantiate horner_frame and horner_snoc for both writes, allowing
    the proof to use the accumulator before and after each update. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local instance] wire

def window (v : Nat → Term) (i : Term) := ((v 1).le i).and (i.lt (v 6))
def previous (v : Nat → Term) (n : Nat) :=
  let j := Term.var (.bound 1)
  Term.all 1 .MathInt ((window v j).imp ((Little.get (v 9) j).eq (Little.get (v n) j)))
def segment (v : Nat → Term) :=
  ((Term.int 0).le (v 1)).and ((v 1).le (v 6))
def room (v : Nat → Term) (n : Nat) :=
  ((segment v).and ((v 6).le (.len (v 9)))).and ((v 6).le (.len (v n)))
def fits (v : Nat → Term) (n : Nat) :=
  (segment v).and ((v 6).lt (.len (v n)))

def carriedBy (v : Nat → Term) (n : Nat) := hornerTerm (v n) (v 1) (v 6) (v 7)
def framed (v : Nat → Term) (n : Nat) := (carriedBy v 9).eq (carriedBy v n)
def extended (v : Nat → Term) (n : Nat) (t : Term) :=
  hornerTerm (v n) (v 1) (plus (v 6) 1) t
def join (v : Nat → Term) (n : Nat) (t : Term) :=
  let c := Little.add (extracted v n) (Little.mul Fold.radix t)
  (extended v n t).eq (hornerTerm (v n) (v 1) (v 6) c)
def equal (v : Nat → Term) (n : Nat) (t : Term) :=
  (extended v n t).eq (carriedBy v n)

def same (g : Obligation) (i j n : Nat) : Rule :=
  let v := localSlot g
  ⟨⟨update v i j n,previous v n,[]⟩,by
    intro p ρ _ facts
    have h := write facts
    dsimp only [v]
    simp only [previous,window,Term.holdsAll,Term.imp,Term.holdsImp,Term.holdsAnd,
      Term.holdsLe,Term.holdsLt,Term.holdsEq,atIndex,Term.valVar,Valuation.same,fresh]
    intro d fit interval
    exact h.rest _ (Int.le_trans h.start interval.1) (Int.ne_of_lt interval.2)⟩

def clauses (g : Obligation) (i j n : Nat) : List Rule :=
  let v := localSlot g
  let inputs := update v i j n
  [same g i j n,
   ⟨⟨inputs,(v 6).inside (v n),[]⟩,by
     intro p ρ _ facts
     have h := write facts
     exact ⟨Int.le_trans h.start h.before,h.room⟩⟩,
   ⟨⟨inputs,room v n,[]⟩,by
     intro p ρ _ facts
     have h := write facts
     have before := Int.le_of_lt h.room
     exact ⟨⟨⟨h.start,h.before⟩,by rw [h.same] at before;exact before⟩,before⟩⟩,
   ⟨⟨inputs,fits v n,[]⟩,by
     intro p ρ _ facts
     have h := write facts
     exact ⟨⟨h.start,h.before⟩,h.room⟩⟩,
   ⟨⟨inputs,framed v n,[v 7]⟩,by
     intro p ρ ints facts
     have h := write facts
     obtain ⟨x,t⟩ := ints _ (.head _)
     rw [framed,Term.holdsEq,carriedBy,carriedBy,sumTermVal,sumTermVal,t,hornerInt,hornerInt]
     have before := Int.le_of_lt h.room
     have first := before
     rw [h.same] at first
     exact congrArg Image.int
       (Varint.frame h.start first before (fun i a k => h.rest i
         (Int.le_trans h.start a) (Int.ne_of_lt k)) x)⟩]

theorem extend {p : Program} {ρ : Valuation} {v : Nat → Term} {i j n : Nat} {t : Term}
    (facts : ∀ u ∈ update v i j n, u.holds p ρ) {x : Int} (tail : t.val p ρ = .int x) :
    (join v n t).holds p ρ := by
  have h := write facts
  simp only [join,extended,Term.holdsEq,sumTermVal,extracted,lowTermVal,atIndex,plus,
    Little.add,Little.mul,Fold.radix,Term.valBin,Term.valInt,Image.numInt,numeric,tail,hornerInt]
  exact congrArg Image.int (snoc h.start h.before h.room)

def laws (v : Nat → Term) : List Rule :=
  let nextTail := quotient (v 7)
  [⟨⟨next v,join v 14 nextTail,[]⟩,by
    intro p ρ _ facts
    exact extend facts (x := ((v 7).val p ρ).num/128) rfl⟩,
   ⟨⟨final v,join v 12 (.int 0),[]⟩,by
     intro p ρ _ facts; exact extend facts (x := 0) rfl⟩,
   ⟨⟨[join v 14 nextTail,strip v 14 11,decompose v],equal v 14 nextTail,[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons,join,strip,decompose,Term.holdsEq] at facts
     obtain ⟨one,two,three,_⟩ := facts
     rw [equal,Term.holdsEq,one,carriedBy,sumTermVal,sumTermVal,Little.add,Term.valBin,two]
     exact congrArg (horner _ _ _) three⟩,
   ⟨⟨[join v 12 (.int 0),strip v 12 7],equal v 12 (.int 0),[v 7]⟩,by
     intro p ρ ints facts
     obtain ⟨x,int⟩ := ints _ (.head _)
     simp only [List.forall_mem_cons,join,strip,Term.holdsEq] at facts
     obtain ⟨one,two,_⟩ := facts
     rw [equal,Term.holdsEq,one,carriedBy,sumTermVal,sumTermVal]
     simp [Little.add,Little.mul,Fold.radix,numeric,two,int]⟩]

#print axioms same
#print axioms extend
#print axioms laws
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
