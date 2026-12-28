import HostLedgerGuards

/-! Follow both writes and the intermediate snapshots. Distinct
    machine index binders are required to pass from value inequality
    to inequality of their numeric projections. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def first := [(z 12).eq (z 1),(w 13).eq (get (a 0) (z 12))]
def written := first ++ [(w 14).eq (sub (w 13) (w 3)),(a 15).eq (put (a 0) (z 12) (w 14))]
def second := [(z 17).eq (z 2),(w 18).eq (get (a 15) (z 17))]
def done := second ++ [(w 19).eq (add (w 18) (w 3)),(a 20).eq (put (a 15) (z 17) (w 19))]

def debitSafe : Group := ⟨[],permitted ++ first ++ [amount,(w 13).range .U64],
  [(sub (w 13) (w 3)).range .U64]⟩
def carried : Group := ⟨[],base ++ written ++ [(a 11).eq (a 0),(a 16).eq (a 15)],
  [(z 2).lt (.len (a 15)),okIndex (a 16) (z 1),okIndex (a 11) (z 1),okIndex (a 16) (z 2)]⟩
def creditSafe : Group := ⟨[1,2],base ++ permitted ++ written ++ second ++
  [amount,(w 18).range .U64],[(add (w 18) (w 3)).range .U64]⟩

abbrev cell (xs : List Image) (i : Int) := nth (.int 0) xs i
def reduced (xs : List Image) (i amount : Int) :=
  replace xs i (.int ((cell xs i).num - amount))
def increased (ys : List Image) (j amount : Int) :=
  replace ys j (.int ((cell ys j).num + amount))

variable {p : Schema.Program} {ρ : Valuation} [Meaning]

theorem range64 {t : Term} : (t.range .U64).holds p ρ ↔
    0 ≤ (t.val p ρ).num ∧ (t.val p ρ).num ≤ 18446744073709551615 := by
  have lo : Goal.low .U64 = 0 := by decide
  have hi : Goal.high .U64 = 18446744073709551615 := by decide
  simp only [Term.range,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt,lo,hi]

theorem readDebit (h : All p ρ first) :
    (w 13).val p ρ = (get (a 0) (z 1)).val p ρ := by
  simp only [first,cons,nil,Term.holdsEq,get,Term.valGet] at h
  rw [h.2.1,h.1]
  rfl

theorem debitValid : debitSafe.Valid p := by
  intro ρ _ h
  simp only [debitSafe,amount,append,cons,nil,range64] at h
  obtain ⟨⟨checks,steps⟩,cash,balance,_⟩ := h
  have ge := (Term.holdsAnd.mp (permittedValid checks)).1
  rw [Term.holdsGe,← readDebit steps] at ge
  simp only [debitSafe,cons,nil,range64,sub,Term.valBin,numeric,Image.numInt,and_true]
  omega

theorem paid (h : All p ρ written) :
    (a 15).val p ρ = .node .list
      (reduced ((a 0).val p ρ).children ((z 1).val p ρ).num ((w 3).val p ρ).num) := by
  obtain ⟨steps,rest⟩ := append.mp h
  have read := readDebit steps
  have copy := Term.holdsEq.mp (cons.mp steps).1
  simp only [cons,nil,Term.holdsEq,put,sub,Term.valSet,Term.valBin,numeric] at rest
  rw [rest.2.1,copy,rest.1,read]
  rfl

theorem deposited (h : All p ρ done) :
    (a 20).val p ρ = .node .list
      (increased ((a 15).val p ρ).children ((z 2).val p ρ).num ((w 3).val p ρ).num) := by
  simp only [done,second,append,cons,nil,Term.holdsEq,put,add,get,Term.valGet,
    Term.valSet,Term.valBin,numeric] at h
  obtain ⟨⟨copy,read,_⟩,made,update,_⟩ := h
  rw [update,made,read,copy]
  rfl

theorem carriedValid : carried.Valid p := by
  intro ρ _ h
  simp only [carried,append,cons,nil,Term.holdsEq] at h
  obtain ⟨⟨entry,left⟩,input,output,_⟩ := h
  obtain ⟨lo,lt,lo',lt',_⟩ := accessible entry
  simp only [carried,cons,nil,okIndex,Term.holdsAnd,Term.holdsLe,Term.holdsLt,
    Term.valLen,Term.valInt,Image.numInt,input,output,paid left,Image.childrenNode,
    reduced,sameSize,and_true]
  exact ⟨lt',⟨lo,lt⟩,⟨lo,lt⟩,lo',lt'⟩

theorem distinct (entry : All p ρ base)
    (typed : ∀ j ∈ [1,2], ∃ i, ρ (.free j (.Int .Usize)) = .int i) :
    ((z 1).val p ρ).num ≠ ((z 2).val p ρ).num := by
  obtain ⟨_,_,_,_,ne⟩ := accessible entry
  obtain ⟨i,fi⟩ := typed 1 (by simp)
  obtain ⟨j,fj⟩ := typed 2 (by simp)
  simp only [z,Term.valVar,fi,fj,Image.numInt,ne_eq,sameInt] at ne ⊢
  exact ne

theorem creditValid : creditSafe.Valid p := by
  intro ρ typed h
  simp only [creditSafe,amount,append,cons,nil,range64] at h
  obtain ⟨⟨⟨⟨entry,checks⟩,left⟩,right⟩,cash,balance,_⟩ := h
  obtain ⟨lo,lt,lo',_,_⟩ := accessible entry
  have ne := distinct entry typed
  have le := (Term.holdsAnd.mp (permittedValid checks)).2
  simp only [second,cons,nil,Term.holdsEq,get,Term.valGet] at right
  obtain ⟨copy,read,_⟩ := right
  have held : (w 18).val p ρ = (get (a 0) (z 2)).val p ρ := by
    rw [read,copy,paid left,Image.childrenNode,reduced,readWrite _ _ lo lt lo',if_neg ne.symm]
    rfl
  simp only [Term.holdsLe,add,top,Term.valInt,Term.valBin,numeric,Image.numInt,← held] at le
  simp only [creditSafe,cons,nil,range64,add,Term.valBin,numeric,Image.numInt,and_true]
  omega

#print axioms creditValid
end Makoto.S1.HostReserve.VC.Package.Ledger
