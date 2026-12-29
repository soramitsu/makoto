import HostQuestionRange
import DataGoalCall

/-! Relate the symbolic loan in a local call to the actual slice
    obtained by a successful read, including the empty slice. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {s : Store} {r a b k n : Nat}
  {σ : Sym} {ρ : Valuation} {t : Term} {data : Value}

private theorem readNat [Meaning] {l m : Nat} (sim : Sim p f ρ σ.cur s)
    (known : σ.at l = some t) (read : s.nat l = some m) :
    0 ≤ (t.val p ρ).num ∧ (t.val p ρ).num.toNat = m := by
  obtain ⟨_,v,_,atSlot,_,seen⟩ := sim l _ known
  simp only [Store.nat,atSlot,Option.bind_eq_bind,Option.bind_some] at read
  split at read <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,lo,rfl⟩ := read
  rw [seesNumber seen,Image.numInt]
  exact ⟨lo,rfl⟩

private theorem readRow (read : Full.view s ⟨r,[.Range a b]⟩ true = some data) :
    ∃ k xs i j, s.locals[r]? = some (.node k xs) ∧ label k = some .list ∧
      s.nat a = some i ∧ s.nat b = some j ∧
      data = .node .array ((xs.take j).drop i) ∧ data.live = true := by
  simp only [Full.view,partly,Bool.true_or,if_true,rowAt,Full.cut,locate,resolve,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists] at read
  obtain ⟨_,⟨_,_,_,⟨⟨k,xs⟩,root,_,rfl,_,got,rfl,rfl,rfl⟩,_,row,i,lo,j,hi,_,_,rfl⟩,_,live,rfl⟩ := read
  rw [Full.get] at got
  cases got
  exact ⟨_,_,i,j,root,by cases k <;> first | rfl | contradiction,lo,hi,rfl,live⟩

theorem rangeInput [Meaning] (sim : Sim p f ρ σ.cur s) (old : σ.low n = true)
    (passed : pass p f σ g k .Ref (.Shared ⟨r,[.Range a b]⟩) = some t)
    (read : Full.view s ⟨r,[.Range a b]⟩ true = some data) :
    t.val p ρ = image data ∧ t.low n = true ∧
    ∀ d ty, g.locals[k]? = some d → d.ty = .Slice ty → data.children.length ≤ most p ty := by
  simp only [pass,checkedLoan,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,decide_eq_true_eq,Option.pure_def,Option.some.injEq] at passed
  obtain ⟨_,_,fromDecl,fromAt,toDecl,toAt,_,⟨can,slice⟩,buf,root,lo,left,hi,right,_,_,rfl⟩ := passed
  obtain ⟨kind,xs,i,j,slot,labelEq,first,last,rfl,live⟩ := readRow read
  obtain ⟨_,_,decl,stored,fit,seen⟩ := sim r _ root
  rw [fromAt] at decl
  cases decl
  rw [slot] at stored
  cases stored
  obtain ⟨ds,eq,len,all⟩ := seesNode labelEq seen
  have short : ds.length ≤ most p (.Int .U8) := by
    have bound := lent can fit
    rw [eq] at bound
    cases bound with | slice small => exact small rfl
  refine ⟨?_,?_,?_⟩
  · obtain ⟨low,loAt⟩ := readNat sim left first
    obtain ⟨high,hiAt⟩ := readNat sim right last
    have delta : ((hi.val p ρ).num - (lo.val p ρ).num).toNat = j-i := by omega
    rw [Term.valLoan,delta,loAt,eq,Image.childrenNode,← List.drop_take]
    apply seesImage _ live
    refine Sees.node rfl (by simp [len]) ?_
    intro idx d v got actual
    simp only [List.getElem?_drop,List.getElem?_take] at got actual
    split at got <;> try contradiction
    split at actual <;> try contradiction
    exact all _ _ _ got actual
  · simp [Term.low,Sym.lowAt old root,Sym.lowAt old left,Sym.lowAt old right]
  · intro d ty at' tyEq
    rw [toAt] at at'
    cases at'
    rw [slice] at tyEq
    cases tyEq
    simp [Value.children]
    omega

#print axioms rangeInput
end Makoto.S1.Raw.Full.HostQuestions
