import DataErasedMoneyReturn

/-! Use the checked write to justify lengths of the newly bound
    subrange, the decimal call arguments, and the return after the
    recursive writer chooses either arm. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7300000

def runLength (s : Term) := Term.app 3 (.cons s (.cons (.len s) .nil))

def core (v : Nat → Term) : List Term :=
  let w := v 6
  [counted (v 4) (v 2),(v 5).eq (v 4),w.eq (v 5),
   (v 18).eq (plus w 2),(v 19).eq (v 18),(v 19).lt (.len (v 17)),
   (v 23).eq (.set false (v 17) (v 19) (v 22)),
   (v 24).eq (fields (v 23) (plus w 3))]

theorem lengthPrefix {p : Program} [Meaning] {ρ : Valuation} {v : Nat → Term}
    (ok : ∀ h ∈ core v, h.holds p ρ) :
    1 ≤ ((v 6).val p ρ).num ∧
      (Term.len (v 24)).val p ρ = (plus (v 6) 3).val p ρ := by
  simp [core,counted,fields,plus,numeric] at ok ⊢
  obtain ⟨⟨⟨_,one⟩,_⟩,a,b,i,j,room,store,take⟩ := ok
  rw [j,i] at room
  rw [b,a] at room take ⊢
  refine ⟨one,?_⟩
  rw [take,store]
  simp only [Image.numInt] at room
  simp [slice,Subrange.unchanged]
  omega

def checkedPrefix (v : Nat → Term) : List Rule :=
  let w := v 6
  let s := v 24
  let earlier := [(v 9).eq (v 8),(v 10).eq w,(v 10).lt (.len (v 8))]
  let domain := (Term.int 0).le w
  let rest := w.le (.len (v 9))
  let enough := w.le (.len s)
  let run := (runLength s).eq w
  [⟨⟨core v ++ earlier,(space w s).and rest,[]⟩,by
      intro m p ρ _ h
      obtain ⟨c,d⟩ := List.forall_mem_append.mp h
      obtain ⟨lo,len⟩ := lengthPrefix c
      dsimp +zetaDelta at d ⊢
      simp at d
      simp only [space,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt,len,plus,Term.valBin,numeric]
      grind only [Image.numInt,Term.valLen]⟩,
   ⟨⟨core v ++ earlier,(domain.and enough).and rest,[]⟩,by
      intro m p ρ _ h
      obtain ⟨c,d⟩ := List.forall_mem_append.mp h
      obtain ⟨lo,len⟩ := lengthPrefix c
      dsimp +zetaDelta at d ⊢
      simp at d
      have count := congrArg Image.num len
      simp [plus,numeric] at count
      grind only [Image.numInt,Term.valLen]⟩,
   ⟨⟨digitsIn s w :: core v,(domain.and enough).and (digitsIn s w),[]⟩,by
      intro m p ρ _ h
      obtain ⟨d,c⟩ := List.forall_mem_cons.mp h
      obtain ⟨lo,len⟩ := lengthPrefix c
      dsimp +zetaDelta at d ⊢
      have count := congrArg Image.num len
      simp [plus,numeric] at count
      exact ⟨⟨by omega,by omega⟩,d⟩⟩,
   ⟨⟨run :: core v,(((Term.int 1).le w).and ((plus w 3).eq (.len s))).and run,[]⟩,by
      intro m p ρ _ h
      obtain ⟨d,c⟩ := List.forall_mem_cons.mp h
      obtain ⟨lo,len⟩ := lengthPrefix c
      exact ⟨⟨lo,len.symm⟩,d⟩⟩]

def cents (v : Nat → Term) : List Rule :=
  let n := v 0
  let units := v 2
  let fraction := v 3
  let w := v 6
  let valid := ((Term.int 0).le fraction).and (fraction.lt (.int 100))
  let recombine := Term.bin .add (.bin .mul units (.int 100)) fraction
  [⟨⟨[room n (v 1),large n],((Term.int 0).lt n).and (n.le (.int 340282366920938463463374607431768211455)),[]⟩,
     by intro m p ρ _ h; exact ⟨(h _ (.head _)).1,(h _ (.tail _ (.head _))).2⟩⟩,
   ⟨⟨[units.eq (divBy n 100),fraction.eq (modBy n 100)],valid.and (recombine.eq n),[n]⟩,by
     intro m p ρ typed h
     obtain ⟨x,hx⟩ := typed n (.head _)
     dsimp +zetaDelta at h hx ⊢
     simp [divBy,modBy,numeric,hx] at h ⊢
     rw [h.1,h.2]
     simp
     omega⟩,
   ⟨⟨[(v 9).eq (v 8),(v 8).eq (v 7),(digitsIn (v 7) w).and ((decimal (v 7) w).eq units),
      (decimal (v 24) w).eq (decimal (v 9) w)],(decimal (v 24) w).eq units,[]⟩,by formatterPost⟩]

def afterCall (v : Nat → Term) : List Rule :=
  let a := (v 9).eq .yes
  let b := (v 9).eq .no
  let k := v 3
  let n := v 1
  let xs := v 13
  let post := (decimal xs n).eq (v 2)
  let known := [writes n (v 2) (v 0),k.eq (minus n 1)]
  [⟨⟨[.bin .or a b,a.imp (sameSize (v 11) (v 8)),a.imp ((v 12).eq (v 11)),
     a.imp (xs.eq (v 12)),b.imp (xs.eq (v 8)),(v 8).eq (.set false (v 0) (v 4) (v 7))] ++ known,
     inside k xs,[]⟩,by formatterPost⟩,
   ⟨⟨[k.eq (minus n 1),digitsIn xs (plus k 1),post],(digitsIn xs n).and post,[n]⟩,by
     intro m p ρ typed h
     obtain ⟨x,hx⟩ := typed n (.head _)
     dsimp +zetaDelta at h hx ⊢
     simp [digitsIn,Term.holdsApp,plus,minus,numeric,hx] at h ⊢
     exact ⟨by simpa [h.1] using h.2.1,h.2.2⟩⟩]

def prefixRules (v : Nat → Term) := checkedPrefix v ++ cents v ++ afterCall v

def prefixes (g : Obligation) := (prefixRules (Shapes.slot g)).any fun q => q.val.applies g

theorem bounded [Meaning] {p : Program} {g : Obligation} (ok : prefixes g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms lengthPrefix
#print axioms checkedPrefix
#print axioms cents
#print axioms afterCall
#print axioms bounded
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
