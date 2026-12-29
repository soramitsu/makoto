import DataErasedMoneyWrites

/-! Reopen a generated bounded universal at a fresh integer index.
    Slots and endpoints keep their values as the quantifier varies. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

def agree (lo hi a b : Term) :=
  let q := Term.var (.bound (named 0))
  Term.all (named 0) .MathInt (((lo.le q).and (q.lt hi)).imp ((read a q).eq (read b q)))

def Agrees (l h : Int) (xs ys : List Image) : Prop :=
  ∀ i : Int, l ≤ i → i < h → Little.cell xs i = Little.cell ys i

variable [Meaning] {p : Program} {ρ : Valuation} {g : Obligation}

def Fixed (t : Term) : Prop :=
  ∀ (p : Program) (ρ : Valuation) (z : Image), t.val p (ρ.with (.bound (named 0)) z) = t.val p ρ

theorem fixedSlot (g : Obligation) (i : Nat) : Fixed (Shapes.slot g i) := by
  intro p ρ z
  unfold Shapes.slot
  cases g.binders[i]? with
  | none => rfl
  | some x =>
    change ρ.with (.bound (named 0)) z x.name = ρ x.name
    simp [Valuation.with,Var.name]

theorem Fixed.length {s : Term} (stable : Fixed s) : Fixed (.len s) := by
  intro p ρ z
  simp [stable p ρ z]

theorem Fixed.add {s : Term} (stable : Fixed s) (k : Int) : Fixed (plus s k) := by
  intro p ρ z
  simp [plus,stable p ρ z]

theorem agreements {l h a b : Term} (ll : Fixed l) (hh : Fixed h) (aa : Fixed a) (bb : Fixed b) :
    (agree l h a b).holds p ρ ↔ Agrees (l.val p ρ).num (h.val p ρ).num
        (a.val p ρ).children (b.val p ρ).children := by
  simp only [agree,Term.holdsAll,Term.holdsImp,Term.holdsAnd,Term.holdsLe,Term.holdsLt,
    Term.holdsEq,pointer,Term.valVar,ll p ρ,hh p ρ,aa p ρ,bb p ρ]
  constructor
  · intro e i lo hi
    exact e (.int i) .math ⟨lo,hi⟩
  · intro e d _ h
    exact e _ h.1 h.2

def subsets (g : Obligation) : List Rule :=
  let v := Shapes.slot g
  let left := agree (.int 0) (v 6) (v 24) (v 9)
  let saved := (v 24).eq (fields (v 23) (plus (v 6) 3))
  let right := agree (plus (v 6) 3) (.len (v 23)) (v 23) (v 1)
  let outside := agree (v 6) (.len (v 7)) (v 7) (v 1)
  [⟨⟨saved :: (v 9).eq (v 8) :: updates v,left,[]⟩,by
    intro m p ρ _ facts
    obtain ⟨eq,others⟩ := List.forall_mem_cons.mp facts
    obtain ⟨same,rest⟩ := List.forall_mem_cons.mp others
    obtain ⟨lo,_,e⟩ := updated rest
    dsimp +zetaDelta only [left]
    rw [agreements (fun _ _ _ => rfl) (fixedSlot g _) (fixedSlot g _) (fixedSlot g _)]
    dsimp +zetaDelta only [saved] at eq
    unfold v at e lo
    simp [fields,plus,numeric,e] at eq
    intro i pos hi
    rw [eq,Term.holdsEq.mp same]
    simp only [Image.childrenNode]
    exact (beforeEnd pos (by omega)).trans (keeps lo pos (.inl hi))⟩,
   ⟨⟨outside :: (v 8).eq (v 7) :: updates v,right,[]⟩,by
    intro m p ρ _ facts
    obtain ⟨prior,others⟩ := List.forall_mem_cons.mp facts
    obtain ⟨same,rest⟩ := List.forall_mem_cons.mp others
    obtain ⟨lo,_,e⟩ := updated rest
    dsimp +zetaDelta only [right,outside] at prior ⊢
    rw [agreements (fixedSlot g _) (fixedSlot g _).length (fixedSlot g _) (fixedSlot g _)] at prior
    rw [agreements ((fixedSlot g _).add _) (fixedSlot g _).length (fixedSlot g _) (fixedSlot g _)]
    intro i pos hi
    simp [plus,numeric] at pos
    rw [Term.holdsEq.mp same] at e
    unfold v at e lo
    rw [e]
    simp only [Term.valLen,Image.numInt,e,change,Subrange.unchanged] at hi
    exact (keeps lo (by omega) (.inr pos)).trans (prior i (by omega) hi)⟩]

def recursiveWrite (g : Obligation) : List Rule :=
  let v := Shapes.slot g
  let last := v 3
  let write := (v 8).eq (.set false (v 0) (v 4) (v 7))
  let suffix := agree last (.len (v 11)) (v 11) (v 8)
  let frame := agree (v 1) (.len (v 13)) (v 13) (v 0)
  let digit := ascii (modBy (v 2) 10)
  let again := (v 9).eq .yes
  let done := (v 9).eq .no
  let chosen := [Term.bin .or again done,again.imp suffix,again.imp ((v 12).eq (v 11)),
    again.imp ((v 13).eq (v 12)),done.imp ((v 13).eq (v 8))]
  let size := sameSize (v 11) (v 8)
  let atLast := [word (v 4),(v 4).eq last,(v 4).lt (.len (v 0))]
  let number := [(v 5).eq (modBy (v 2) 10),(v 6).eq (v 5),(v 7).eq (ascii (v 6))]
  [⟨⟨[suffix,size,write,(v 12).eq (v 11)] ++ atLast ++ number,(read (v 12) last).eq digit,[]⟩,by
    intro m p ρ _ facts
    obtain ⟨pr,rest⟩ := List.forall_mem_cons.mp facts
    dsimp +zetaDelta only [suffix,last] at pr
    rw [agreements (fixedSlot g _) (fixedSlot g _).length (fixedSlot g _) (fixedSlot g _)] at pr
    dsimp +zetaDelta at rest ⊢
    simp [sameSize,word,unsigned,ascii,modBy,numeric] at rest
    obtain ⟨len,store,same,⟨lo,_⟩,j,fits,mod',x,byte⟩ := rest
    rw [j] at lo fits store
    rw [store] at len
    simp only [Image.childrenNode,Subrange.unchanged] at len
    simp only [pointer,same]
    simp only [Term.valLen,Image.numInt] at pr
    rw [pr _ (Int.le_refl _) (by omega),store]
    rw [Image.childrenNode,Little.atIndex lo fits]
    simp [byte,x,mod',ascii,modBy,numeric]⟩,
   ⟨⟨chosen ++ [word (v 4),(v 4).eq last,last.eq (minus (v 1) 1),write],frame,[]⟩,by
    intro m p ρ _ facts
    dsimp +zetaDelta at facts ⊢
    rw [agreements (fixedSlot g _) (fixedSlot g _).length (fixedSlot g _) (fixedSlot g _)]
    simp only [List.forall_mem_cons,Term.holdsOr,Term.holdsImp,
      Term.holdsEq,agreements (fixedSlot g 3) (fixedSlot g 11).length (fixedSlot g 11) (fixedSlot g 8),
      word,unsigned,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt,minus,Term.valBin,numeric] at facts
    obtain ⟨cases',pr,copy,run,stop,⟨lo,_⟩,idx,pos,e,_⟩ := facts
    intro i left right
    have kept : Little.cell ((Shapes.slot g 8).val p ρ).children i =
        Little.cell ((Shapes.slot g 0).val p ρ).children i := by
      rw [e]
      rw [idx,pos] at lo
      simp only [Image.numInt] at lo
      simp only [Term.valSet,Image.childrenNode,idx,pos,Image.numInt]
      exact Little.other lo (by omega) (by omega)
    rcases cases' with ok | no
    · simp only [Term.valLen,Image.numInt] at right pr
      rw [run ok,copy ok] at right ⊢
      refine (pr ok i ?_ right).trans kept
      rw [pos,Image.numInt]
      omega
    · rw [stop no]
      exact kept⟩]

def preserved (g : Obligation) :=
  (subsets g ++ recursiveWrite g).any fun q => q.val.applies g

theorem preservation (ok : preserved g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms recursiveWrite
#print axioms preservation
#print axioms subsets
#print axioms fixedSlot
#print axioms agreements
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
