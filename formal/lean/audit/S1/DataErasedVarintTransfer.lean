import DataErasedVarintCanonical

/-! The remaining outcome is exactly that of varint_fold. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
attribute [local instance] wire

def progress (v : Nat → Term) (j : Nat) :=
  (((v 2).lt (v j)).and ((v j).le (v 1))).and ((Scan.sub (v j) (v 2)).le (.int 10))

def advance (v : Nat → Term) (j : Nat) := (v j).eq (plus (index v) 1)

def actual (v : Nat → Term) (r a : Term) (j : Nat) :=
  (Fold.unwrap r a).eq (read0 (v 0) (v 2) (v j))

def errors (v : Nat → Term) (r x other : Term) : List Rule :=
  [Fold.vacuous r x (readOk v),Fold.vacuous r x (progress v 2),
    Fold.vacuous r x (advance v 2),Fold.vacuous r x (actual v r other 2),Fold.unchanged r (v 2)]

def cap (v : Nat → Term) := (read0 (v 0) (v 2) (plus (v 7) 1)).le Fold.maximum
def accepted (v : Nat → Term) := Scan.no (v 20) :: (review v ++ valid v)
def returned (v : Nat → Term) := Fold.tag (v 21) 0
def moved (v : Nat → Term) := [(v 23).eq (v 22),(v 24).eq (v 21),(v 25).eq (v 24)]
def advanced (v : Nat → Term) := (returned v).imp ((v 22).eq (plus (v 7) 1))

variable {v : Nat → Term} {p : Program} {ρ : Valuation}

theorem equivalent (facts : ∀ t ∈ accepted v, t.holds p ρ)
    (typed : ∃ n, (v 7).val p ρ = .int n) (bound : ∃ n, (v 1).val p ρ = .int n)
    (start : ∃ n, (v 2).val p ρ = .int n) : (readOk v).holds p ρ ↔ (cap v).holds p ρ := by
  simp only [accepted,List.forall_mem_cons,List.forall_mem_append] at facts
  obtain ⟨off,test,seen⟩ := facts
  have pass := (rejected test).2.mp off
  have h := locate seen typed bound
  simp only [readOkHolds,Ok,h.stopped,cap,Term.holdsLe,valRead,plus,
    Little.add,Term.valBin,Term.valInt,Image.numInt,numeric,Fold.maximum]
  refine ⟨fun ok => ok.1.2,fun small => ⟨⟨Int.le_trans h.start h.lo,small⟩,?_⟩⟩
  dsimp only at pass
  obtain ⟨i,at'⟩ := typed
  obtain ⟨a,lo⟩ := start
  have size := h.lo
  by_cases canon : (v 3).val p ρ = .bool true
  · by_cases same : (v 7).val p ρ = (v 2).val p ρ
    · exact .inl (.inr same)
    · right
      intro zero
      exact pass ⟨⟨canon,by grind only [Image.numInt]⟩,zero⟩
  · exact .inl (.inl canon)

theorem sameTag {j : Nat} (facts : ∀ t ∈ moved v, t.holds p ρ) :
    (Fold.tag (v 25) j).holds p ρ ↔ (Fold.tag (v 21) j).holds p ρ := by
  simp [moved] at facts
  simp [Fold.tag,facts.2.2,facts.2.1]

theorem atNext (facts : ∀ t ∈ advanced v :: moved v, t.holds p ρ)
    (here : (Fold.tag (v 25) 0).holds p ρ) :
    (v 23).val p ρ = (plus (v 7) 1).val p ρ := by
  obtain ⟨equal,rest⟩ := List.forall_mem_cons.mp facts
  have tag := (sameTag rest).mp here
  rw [advanced,Term.imp,Term.holdsImp] at equal
  simp [moved] at rest
  exact rest.1.trans (equal tag)

def resultRules (v : Nat → Term) : List Rule :=
  let success := Fold.tag (v 25) 0
  let range := [v 7,v 1,v 2]
  let pre := advanced v :: moved v
  [⟨⟨(returned v).imp (cap v) :: (moved v ++ accepted v),success.imp (readOk v),range⟩,by
     intro p ρ ints facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨test,eq,values⟩ := facts
     have h := equivalent values (ints _ (.head _)) (ints _ (.tail _ (.head _)))
       (ints _ (.tail _ (.tail _ (.head _))))
     rw [Term.imp,Term.holdsImp] at test ⊢
     exact fun t => h.mpr (test ((sameTag eq).mp t))⟩,
   ⟨⟨(cap v).imp (returned v) :: (moved v ++ accepted v),(readOk v).imp success,range⟩,by
     intro p ρ ints facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨test,eq,values⟩ := facts
     have h := equivalent values (ints _ (.head _)) (ints _ (.tail _ (.head _)))
       (ints _ (.tail _ (.tail _ (.head _))))
     rw [Term.imp,Term.holdsImp] at test ⊢
     exact fun ok => (sameTag eq).mpr (test (h.mp ok))⟩,
   ⟨⟨pre ++ valid v,success.imp (progress v 23),range⟩,by
     intro p ρ ints facts
     obtain ⟨eq,values⟩ := List.forall_mem_append.mp facts
     obtain ⟨_,_,low,hi,_,limit⟩ := locate values (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     rw [Term.imp,Term.holdsImp]
     intro yes
     simp [progress,Scan.sub,atNext eq yes,plus,Little.add,numeric]
     omega⟩,
   ⟨⟨pre ++ valid v,success.imp (advance v 23),range⟩,by
     intro p ρ ints facts
     obtain ⟨eq,values⟩ := List.forall_mem_append.mp facts
     have h := locate values (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     rw [Term.imp,Term.holdsImp]
     intro yes
     simp only [advance,index,Term.holdsEq,plus,Little.add,Term.valBin,valStop,h.stopped,atNext eq yes]⟩,
   ⟨⟨(Fold.tag (v 21) 1).imp ((v 22).eq (v 2)) :: moved v,
      (Fold.tag (v 25) 1).imp ((v 23).eq (v 2)),[]⟩,by
     intro p ρ _ facts
     obtain ⟨eq,rest⟩ := List.forall_mem_cons.mp facts
     rw [Term.imp,Term.holdsImp] at eq ⊢
     intro failed
     have h := eq ((sameTag rest).mp failed)
     simp [moved] at rest
     exact rest.1.trans h⟩]

#print axioms equivalent
#print axioms atNext
#print axioms resultRules
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
