import HostSearchLoop

/-! Derive both postcondition arms. The successful comparison uses the
    declared carriers, so equality of numeric projections suffices for
    equality of logical values. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema ArrayRecipe
set_option autoImplicit false
set_option maxHeartbeats 2200000

section
variable [Meaning] {p : Schema.Program} {ρ : Valuation} {a k r : Term} {d y : Image}

def Stable (p : Schema.Program) (ρ : Valuation) (a : Term) (d : Image) :=
  ∀ i x, a.val p (ρ.with (.bound i) x) = d

theorem present (xs : Stable p ρ a d) (target : Stable p ρ k y) {x : Image}
    (out : r.val p ρ = .node .some [x]) :
    (result a k r).holds p ρ ↔ x.num < d.children.length ∧ elem d x.num = y := by
  rw [result,Term.holdsPick,out]
  change (Term.bin .and (lt (b 1) a.len) (eq (get a (b 1)) k)).holds p
    (ρ.with (.bound 1) x) ↔ _
  rw [Term.holdsAnd,lt,eq,get,b,Term.holdsLt,Term.holdsEq,Term.valLen,Term.valGet,
    xs 1 x,target 1 x,Term.valVar]
  simp only [Valuation.with,ite_true]
  rfl

theorem absent (xs : Stable p ρ a d) (target : Stable p ρ k y)
    (out : r.val p ρ = .node .none []) :
    (result a k r).holds p ρ ↔ ∀ i : Int, 0 ≤ i → i < d.children.length → elem d i ≠ y := by
  rw [result,Term.holdsPick,out]
  change (Term.pick opt (some 0) none r (.all 3 mint (.bin .imp (between (.int 0) (b 3) a.len)
    (.bin .ne (get a (b 3)) k))) (.prop false)).holds p ρ ↔ _
  rw [Term.holdsPick,out]
  change (Term.all 3 mint (.bin .imp (between (.int 0) (b 3) a.len)
    (.bin .ne (get a (b 3)) k))).holds p ρ ↔ _
  rw [allInt]
  apply forall_congr'
  intro i
  rw [Term.holdsImp,between,Term.holdsAnd,lt,le,get,b,Term.holdsLe,Term.holdsLt,
    Term.holdsNe,Term.valInt,Term.valLen,Term.valGet,xs 3 (.int i),target 3 (.int i),Term.valVar]
  simp only [Valuation.with,ite_true,num,and_imp]
  rfl

theorem variableStable (i : Nat) (t : Schema.Ty) :
    Stable p ρ (v i t) (ρ (.free i t)) := by
  intro j x
  simp [v,Valuation.with]

omit [Meaning] in
private theorem hit (xs : Fit p false bytes d) (target : Fit p false u32 y) {i : Int}
    (lo : 0 ≤ i) (hi : i < d.children.length) (h : (elem d i).num = y.num) : elem d i = y := by
  cases xs with
  | @slice _ vs len all =>
    change i < vs.length at hi
    have idx : i.toNat < vs.length := by omega
    have pick : elem (.node .list vs) i = vs[i.toNat] := by simp [elem,nth,Image.children,lo,idx]
    rw [pick] at h ⊢
    have carrier := all _ (List.getElem_mem idx)
    generalize vs[i.toNat] = z at carrier h ⊢
    cases carrier
    cases target
    rw [num,num] at h
    rw [h]

end

attribute [local simp] v u o key list num eq lt Term.yes Term.no isTrue isFalse

def foundRow : Rule :=
  ⟨[within (u 9), eq (u 10) (u 9),lt (u 10) list.len,load,lessTest,no 12,moreTest,no 15,
    eq (o 17) (someResult (u 9))],
    result list key (o 17),[(0,bytes),(1,u32)],by
    intro _ p ρ _ typed h
    simp [within,pos,le,load,get,lessTest,moreTest,no,someResult,Image.children] at h
    obtain ⟨bounds,atNine,small,read,less,notLess,more,notMore,out⟩ := h
    have lt := (isFalse _).mp (less.symm.trans notLess)
    have gt := (isFalse _).mp (more.symm.trans notMore)
    rw [atNine] at small read
    rw [read] at lt gt
    rw [present (p := p) (ρ := ρ) (a := list) (k := key) (r := o 17) (x := ρ (.free 9 usize)) (variableStable 0 bytes) (variableStable 1 u32) out]
    refine ⟨small,hit (typed (0,bytes) (by simp)) (typed (1,u32) (by simp)) bounds.1 small ?_⟩
    exact Int.le_antisymm (Int.le_of_not_gt gt) (Int.le_of_not_gt lt)⟩

def missedRow : Rule :=
  simple [loFact (u 4),hiFact (u 5),guardTest,no 6,eq (o 20) noResult]
    (result list key (o 20)) (by
      intro _ p ρ h
      simp only [givenCons,givenNil,and_true,lessHold,greaterHold] at h
      obtain ⟨before,after,cond,off,out⟩ := h
      simp [guardTest,no,noResult] at cond off out
      have stop := (isFalse _).mp (cond.symm.trans off)
      rw [absent (p := p) (ρ := ρ) (a := list) (k := key) (r := o 20) (variableStable 0 bytes) (variableStable 1 u32) out]
      intro i lo hi same
      by_cases e : i < (ρ (.free 4 usize)).num
      · have h := before i lo e
        change elem (arr ρ) i = target ρ at same
        rw [same] at h
        exact Int.lt_irrefl _ h
      · have h := after i (by omega) hi
        change elem (arr ρ) i = target ρ at same
        rw [same] at h
        exact Int.lt_irrefl _ h)

def searchRows := initial ++ loopRows ++ arithmetic ++ [foundRow,missedRow]

end Makoto.S1.Raw.Full.Goal.Search
