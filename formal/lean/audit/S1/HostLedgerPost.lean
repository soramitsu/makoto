import HostLedgerWrite

/-! Two valid, distinct writes subtract and add the same amount.
    Derive the frame condition at every quantified index and the
    recursive sum equality directly from the list semantics. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def changed (xs : List Image) (i j amount : Int) :=
  increased (reduced xs i amount) j amount

theorem totals {xs : List Image} {i j : Int} (amount : Int)
    (lo : 0 ≤ i) (hi : i < xs.length) (lo' : 0 ≤ j) (hi' : j < xs.length) :
    ((changed xs i j amount).map Image.num).sum = (xs.map Image.num).sum := by
  have si : i.toNat < xs.length := by omega
  have sj : j.toNat < (reduced xs i amount).length := by
    rw [reduced,sameSize]
    omega
  unfold changed increased
  rw [replace,if_pos lo',replaceTotal _ (.int 0) sj,Image.numInt,cell,nth,if_pos lo']
  have step : ((reduced xs i amount).map Image.num).sum = (xs.map Image.num).sum - amount := by
    unfold reduced
    rw [replace,if_pos lo,replaceTotal _ (.int 0) si,Image.numInt,cell,nth,if_pos lo]
    omega
  omega

theorem changedAt {xs : List Image} {i j : Int} (amount : Int)
    (lo : 0 ≤ i) (hi : i < xs.length) (lo' : 0 ≤ j) (hi' : j < xs.length)
    (ne : i ≠ j) (k : Int) (pos : 0 ≤ k) :
    cell (changed xs i j amount) k =
      if k = j then .int ((cell xs j).num + amount) else
      if k = i then .int ((cell xs i).num - amount) else cell xs k := by
  have sj : j < (reduced xs i amount).length := by rw [reduced,sameSize]; exact hi'
  unfold changed increased cell
  rw [readWrite _ _ lo' sj pos]
  unfold reduced
  rw [readWrite _ _ lo hi lo',if_neg ne.symm,readWrite _ _ lo hi pos]

def success : Group := ⟨[1,2],base ++ written ++ done,
  [okIndex (a 20) (z 2),
   (Term.yes.eq .yes).imp (debit (a 20)),(Term.yes.eq .yes).imp (credit (a 20)),
   (Term.not (Term.yes.eq .yes)).imp ((a 20).eq (a 0)),
   unchanged (a 0) (a 20) (z 1) (z 2),(total (a 20)).eq (total (a 0))]⟩

variable {p : Schema.Program} [m : Meaning]

theorem successValid (eqs : Follows p m) (seen : recognized p = true) : success.Valid p := by
  intro ρ typed h
  simp only [success,append] at h
  obtain ⟨⟨entry,one⟩,two⟩ := h
  obtain ⟨lo,lt,lo',lt',ne⟩ := accessible entry
  obtain ⟨i,fi⟩ := typed 1 (by simp [success])
  obtain ⟨j,fj⟩ := typed 2 (by simp [success])
  simp only [z,Term.valVar,fi,fj,Image.numInt,ne_eq,sameInt] at lo lt lo' lt' ne
  let xs := ((a 0).val p ρ).children
  let cash := ((w 3).val p ρ).num
  have writtenBoth : (a 20).val p ρ = .node .list (changed xs i j cash) := by
    rw [deposited two,paid one]
    simp only [z,Term.valVar,fi,fj,Image.numInt]
    rfl
  have size : (changed xs i j cash).length = xs.length := by
    rw [changed,increased,sameSize,reduced,sameSize]
  have read := changedAt cash lo lt lo' lt' ne
  simp only [success,cons,nil,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [okIndex,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valLen,Term.valInt,
      z,Term.valVar,fj,Image.numInt,writtenBoth,Image.childrenNode,size]
    exact ⟨lo',lt'⟩
  · rw [Term.holdsImp]
    intro _
    simp only [debit,Term.holdsEq,get,sub,Term.valBin,numeric,Term.valGet,writtenBoth,
      Image.childrenNode,z,Term.valVar,fi,Image.numInt]
    exact (read i lo).trans (by rw [if_neg ne,if_pos rfl]; rfl)
  · rw [Term.holdsImp]
    intro _
    simp only [credit,Term.holdsEq,get,add,Term.valBin,numeric,Term.valGet,writtenBoth,
      Image.childrenNode,z,Term.valVar,fj,Image.numInt]
    exact (read j lo').trans (by rw [if_pos rfl]; rfl)
  · simp
  · rw [unchanged,Term.holdsAll]
    intro d fit
    cases fit with
    | @math k =>
      simp only [okIndex,Term.holdsImp,Term.holdsAnd,Term.holdsLe,Term.holdsNe,
        Term.holdsEq,get,Term.valGet,Term.valInt,z,a,Term.valVar,Valuation.with,
        reduceCtorEq,if_true,if_false,fi,fj,Image.numInt,ne_eq,sameInt]
      rintro ⟨pos,_⟩ ⟨first,second⟩
      simp only [a,Term.valVar] at writtenBoth
      rw [writtenBoth,Image.childrenNode]
      exact (read k pos).trans (by rw [if_neg second,if_neg first]; rfl)
  · simp only [total,Term.holdsEq,Term.valApp,Term.valCons,Term.valNil,Image.childrenNode,
      writtenBoth,sumAt eqs seen]
    exact congrArg Image.int (totals cash lo lt lo' lt')

#print axioms successValid
end Makoto.S1.HostReserve.VC.Package.Ledger
