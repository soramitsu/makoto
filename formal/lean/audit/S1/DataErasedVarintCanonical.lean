import DataErasedVarintLocate

/-! The canonical guard rejects exactly a redundant zero after one or
    more continuing digits. The other two early exits have no stop. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 8192
attribute [local instance] wire

def strict (v : Nat → Term) :=
  let t := Scan.yes (v 3)
  let f := Scan.no (v 3)
  [Term.bin .or t f,t.imp (Scan.test (v 11) (.bin .gt (v 7) (v 4))),
   t.imp ((v 12).eq (v 11)),f.imp (Scan.no (v 13)),
   t.imp ((v 14).eq (v 12)),f.imp ((v 14).eq (v 13))]
def redundant (v : Nat → Term) :=
  let t := Scan.yes (v 14)
  let f := Scan.no (v 14)
  [t.imp ((v 15).eq (v 7)),t.imp ((v 16).eq (Little.get (v 0) (v 15))),
   t.imp (Scan.test (v 17) ((v 16).eq (.int 0))),t.imp ((v 18).eq (v 17)),
   f.imp (Scan.no (v 19)),t.imp ((v 20).eq (v 18)),f.imp ((v 20).eq (v 19))]
def review (v : Nat → Term) :=
  [key v,(atTerm (v 0) (v 7)).eq (Little.get (v 0) (v 7))] ++ (strict v ++ redundant v)

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem condition (facts : ∀ t ∈ strict v, t.holds p ρ) :
    let z := fun i => (v i).val p ρ
    let run := (z 3) = .bool true ∧ (z 4).num < (z 7).num
    (z 14 = .bool true ↔ run) ∧ (z 14 = .bool false ↔ ¬run) := by
  simp only [strict,List.forall_mem_cons,Scan.test,Scan.yes,Scan.no,Term.imp,
    Term.holdsImp,Term.holdsOr,Term.holdsEq,Term.valTest,Term.holdsGt] at facts
  obtain ⟨either,a,b,c,d,e,_⟩ := facts
  dsimp only
  rcases either with t|f
  · rw [d t,b t,a t]
    simp [t,Scan.decision,Scan.reject]
  · rw [e f,c f]
    simp [f]

theorem rejected (facts : ∀ t ∈ review v, t.holds p ρ) :
    let z := fun i => (v i).val p ρ
    let bad := (z 3 = .bool true ∧ (z 2).num < (z 7).num) ∧
      atByte (z 0).children (z 7).num = .int 0
    (z 20 = .bool true ↔ bad) ∧ (z 20 = .bool false ↔ ¬bad) := by
  simp only [review,List.forall_mem_append] at facts
  obtain ⟨before,test,body⟩ := facts
  have h := condition test
  simp only [key,List.forall_mem_cons,Term.holdsEq,atTermVal,atIndex] at before
  simp only [redundant,List.forall_mem_cons,Scan.test,Scan.yes,Scan.no,Term.imp,Term.holdsImp,
    Term.holdsEq,Term.valTest,Term.valInt,atIndex] at body
  obtain ⟨a,b,c,d,e,f,g,_⟩ := body
  dsimp only at h ⊢
  rw [before.1] at h
  by_cases run : (v 3).val p ρ = .bool true ∧ ((v 2).val p ρ).num < ((v 7).val p ρ).num
  · have t := h.1.mpr run
    rw [f t,d t,c t,b t,a t,before.2.1]
    simp only [run,true_and,Scan.decision,Scan.reject]
  · have t := h.2.mpr run
    rw [g t,e t]
    simp [run]

def expired (v : Nat → Term) :=
  ((Scan.sub (v 5) (v 4)).eq (.int 10)).imp ((found v).eq (.int (-1)))

def early (v : Nat → Term) : List Rule :=
  let none := ((v 5).eq (v 1)).imp ((found v).eq (.int (-1)))
  [⟨⟨[none,isEnd v,Scan.yes (v 8)] ++ base v,(readOk v).imp (Fold.tag (v 10) 0),[]⟩,by
    intro p ρ _ facts
    simp [none,base,isEnd,Scan.yes,Term.yes,Scan.test,key,Term.imp,found,valStop] at facts
    obtain ⟨end',test,yes,rest⟩ := facts
    have eq := Scan.decision.mp (test.symm.trans yes)
    simp only [Term.imp,Term.holdsImp,readOkHolds,Ok]
    have bad := end' (by grind only)
    intro ok
    have h := ok.1.1
    rw [← rest.1,bad,Image.numInt] at h
    omega⟩,
   ⟨⟨[expired v,ten v,Scan.yes (v 10),len v] ++ base v,
       (readOk v).imp (Fold.tag (v 12) 0),[]⟩,by
     intro p ρ _ facts
     simp [expired,base,ten,Scan.yes,Term.yes,Scan.test,key,len,Scan.sub,numeric,
       Term.imp,found,valStop] at facts
     obtain ⟨end',test,yes,move,rest⟩ := facts
     have eq := Scan.decision.mp (test.symm.trans yes)
     simp only [Term.imp,Term.holdsImp,readOkHolds,Ok]
     have bad := end' (by grind only [Image.numInt])
     intro ok
     have h := ok.1.1
     rw [← rest.1,bad,Image.numInt] at h
     omega⟩,
   ⟨⟨Scan.yes (v 20) :: (review v ++ valid v),(readOk v).imp (Fold.tag (v 22) 0),[v 7,v 1]⟩,by
     intro p ρ ints facts
     simp only [List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨t,checks,inRange⟩ := facts
     obtain ⟨⟨yes,lt⟩,eq⟩ := (rejected checks).1.mp t
     have h := locate inRange (ints _ (.head _)) (ints _ (.tail _ (.head _)))
     simp only [Term.imp,Term.holdsImp,readOkHolds,Ok,h.stopped]
     intro ok
     rcases ok.2 with (off|same)|ne
     · exact (off yes).elim
     · dsimp only at lt;rw [same] at lt; omega
     · exact (ne eq).elim⟩]

#print axioms condition
#print axioms rejected
#print axioms early
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
