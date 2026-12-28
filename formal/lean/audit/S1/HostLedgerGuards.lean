import HostLedgerRows

/-! The two indices are machine-sized and distinct. Both failure
    returns preserve the input, and their guards decide which of
    the two success conditions is false. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def base := [(z 1).range .Usize,(z 2).range .Usize,requires (a 0) (z 1) (z 2)]
def sized := (Term.len (a 5)).eq (.len (a 0))
def amount := (w 3).range .U64
def debit (ys : Term) := (get ys (z 1)).eq (sub (get (a 0) (z 1)) (w 3))
def credit (ys : Term) := (get ys (z 2)).eq (add (get (a 0) (z 2)) (w 3))
def total (xs : Term) := Term.app 0 (.cons xs .nil)
def allowed := enough (a 0) (z 1) (z 2) (w 3)
def lowFunds := [(z 4).eq (z 1),(w 5).eq (get (a 0) (z 4)),
  (b 6).eq (.test false ((w 5).lt (w 3)))]
def tooMuch := [(z 7).eq (z 2),(w 8).eq (get (a 0) (z 7)),
  (w 9).eq (sub top (w 3)),(b 10).eq (.test false (.bin .gt (w 8) (w 9)))]
def permitted := lowFunds ++ [(b 6).eq .no] ++ tooMuch ++ [(b 10).eq .no]
def quantified := Term.var (.free 6 .MathInt)

def basic : Group := ⟨[],base,[(z 1).lt (.len (a 0)),(z 2).lt (.len (a 0)),
  okIndex (a 0) (z 1),okIndex (a 0) (z 2)]⟩
def both : Group := ⟨[],base ++ [sized],[okIndex (a 5) (z 1),okIndex (a 5) (z 2)]⟩
def other : Group := ⟨[],[sized,okIndex (a 5) quantified],
  [okIndex (a 5) quantified,okIndex (a 0) quantified]⟩
def limit : Group := ⟨[],[amount],[(sub top (w 3)).range .U64]⟩
def refusedPosts : List Term :=
  [(Term.no.eq .yes).imp (debit (a 0)),(Term.no.eq .yes).imp (credit (a 0)),
   (Term.not (Term.no.eq .yes)).imp ((a 0).eq (a 0)),unchanged (a 0) (a 0) (z 1) (z 2),
   (total (a 0)).eq (total (a 0))]
def noFunds : Group := ⟨[],lowFunds ++ [(b 6).eq .yes],
  (Term.bin .iff (Term.no.eq .yes) allowed) :: refusedPosts⟩
def noRoom : Group := ⟨[],tooMuch ++ [(b 10).eq .yes],
  (Term.bin .iff (Term.no.eq .yes) allowed) :: refusedPosts⟩
def accepted : Group := ⟨[],permitted,[.bin .iff (Term.yes.eq .yes) allowed]⟩

variable {p : Schema.Program} {ρ : Valuation} [Meaning]

theorem accessible (h : All p ρ base) :
    0 ≤ ((z 1).val p ρ).num ∧ ((z 1).val p ρ).num < ((a 0).val p ρ).children.length ∧
    0 ≤ ((z 2).val p ρ).num ∧ ((z 2).val p ρ).num < ((a 0).val p ρ).children.length ∧
    (z 1).val p ρ ≠ (z 2).val p ρ := by
  simp only [base,cons,nil,Term.range,requires,Term.holdsAnd,Term.holdsNe,Term.holdsLe,
    Term.holdsLt,Term.valInt,Term.valLen,Image.numInt] at h
  obtain ⟨⟨lo,_⟩,⟨lo',_⟩,⟨⟨lt,lt'⟩,ne⟩,_⟩ := h
  exact ⟨lo,lt,lo',lt',ne⟩

theorem basicValid : basic.Valid p := by
  intro ρ _ h
  obtain ⟨lo,lt,lo',lt',_⟩ := accessible h
  exact cons.mpr ⟨lt,cons.mpr ⟨lt',cons.mpr ⟨Term.holdsAnd.mpr ⟨lo,lt⟩,
    cons.mpr ⟨Term.holdsAnd.mpr ⟨lo',lt'⟩,nil.mpr trivial⟩⟩⟩⟩

theorem bothValid : both.Valid p := by
  intro ρ _ h
  obtain ⟨prior,rest⟩ := append.mp h
  obtain ⟨lo,lt,lo',lt',_⟩ := accessible prior
  simp only [cons,nil,sized,Term.holdsEq,Term.valLen,sameInt] at rest
  simp only [both,cons,nil,okIndex,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valLen,
    Term.valInt,Image.numInt,rest.1,and_true]
  exact ⟨⟨lo,lt⟩,lo',lt'⟩

theorem otherValid : other.Valid p := by
  intro ρ _ h
  simp only [other,cons,nil,sized,okIndex,Term.holdsEq,Term.valLen,sameInt,
    Term.holdsLe,Term.holdsLt,Term.holdsAnd,Image.numInt] at h ⊢
  obtain ⟨eq,inside,_⟩ := h
  exact ⟨inside,eq ▸ inside,trivial⟩

theorem limitValid : limit.Valid p := by
  intro ρ _ h
  simp only [limit,amount,cons,nil,Term.range,Term.holdsAnd,Term.holdsLe,
    sub,Term.valBin,Term.valInt,Image.numInt,numeric,top,and_true] at h ⊢
  have lo : Goal.low .U64 = 0 := by decide
  have hi : Goal.high .U64 = 18446744073709551615 := by decide
  rw [lo,hi] at h ⊢
  omega

theorem failed : All p ρ refusedPosts := by
  simp [refusedPosts,cons,nil,unchanged]

theorem firstGuard (h : All p ρ lowFunds) :
    (b 6).val p ρ = judged (((get (a 0) (z 1)).val p ρ).num < ((w 3).val p ρ).num) := by
  simp only [lowFunds,cons,nil,Term.holdsEq,get,Term.valGet,Term.valTest,Term.holdsLt] at h
  obtain ⟨copy,read,test,_⟩ := h
  rw [test,read,copy]
  rfl

theorem secondGuard (h : All p ρ tooMuch) :
    (b 10).val p ρ = judged (((get (a 0) (z 2)).val p ρ).num >
      18446744073709551615 - ((w 3).val p ρ).num) := by
  simp only [tooMuch,cons,nil,Term.holdsEq,get,Term.valGet,Term.valTest,Term.holdsGt,
    sub,Term.valBin,numeric] at h
  obtain ⟨copy,read,diff,test,_⟩ := h
  rw [test,read,copy,diff]
  rfl

theorem denial (bad : ¬allowed.holds p ρ) :
    (Term.bin .iff (Term.no.eq .yes) allowed).holds p ρ := by
  simp [bad]

theorem lowValid : noFunds.Valid p := by
  intro ρ _ h
  obtain ⟨guards,rest⟩ := append.mp h
  have low := testTrue.mp ((firstGuard guards).symm.trans (Term.holdsEq.mp (cons.mp rest).1))
  refine cons.mpr ⟨denial ?_,failed⟩
  simp only [allowed,enough,Term.holdsAnd,Term.holdsGe]
  omega

theorem highValid : noRoom.Valid p := by
  intro ρ _ h
  obtain ⟨guards,rest⟩ := append.mp h
  have high := testTrue.mp ((secondGuard guards).symm.trans (Term.holdsEq.mp (cons.mp rest).1))
  refine cons.mpr ⟨denial ?_,failed⟩
  simp only [allowed,enough,Term.holdsAnd,Term.holdsLe,add,top,Term.valInt,Term.valBin,
    Image.numInt,numeric]
  omega

theorem permittedValid (h : All p ρ permitted) : allowed.holds p ρ := by
  simp only [permitted,append] at h
  obtain ⟨⟨⟨one,left⟩,two⟩,right⟩ := h
  have debit := testFalse.mp ((firstGuard one).symm.trans (Term.holdsEq.mp (cons.mp left).1))
  have credit := testFalse.mp ((secondGuard two).symm.trans (Term.holdsEq.mp (cons.mp right).1))
  simp only [allowed,enough,Term.holdsAnd,Term.holdsLe,Term.holdsGe,add,top,Term.valInt,
    Term.valBin,Image.numInt,numeric]
  omega

theorem acceptedValid : accepted.Valid p := by
  intro ρ _ h
  exact cons.mpr ⟨Term.holdsIff.mpr ⟨fun _ => permittedValid h,fun _ => rfl⟩,nil.mpr trivial⟩

def guards := [basic,both,other,limit,noFunds,noRoom,accepted]
theorem guardsValid : ∀ u ∈ guards, u.Valid p := by
  intro u mem
  simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact basicValid
  · exact bothValid
  · exact otherValid
  · exact limitValid
  · exact lowValid
  · exact highValid
  · exact acceptedValid

#print axioms guardsValid
end Makoto.S1.HostReserve.VC.Package.Ledger
