import HostQuestionWindow

/-! The list terms generated for a write window follow from every
    allowed reply, including unsuccessful calls. This uses the old
    bytes at dispatch and the actual fresh bytes of that reply. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def bytes (xs : List Int) : Image := .node .list (xs.map Image.int)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {xs ys fresh : List Int}
  {id : Nat} {old current status lo hi : Term}

theorem spliceValue (a : old.val p ρ = bytes xs) (w : current.val p ρ = bytes ys) :
    (Term.splice old lo hi current).val p ρ =
      bytes (V2.list_splice xs (lo.val p ρ).num (hi.val p ρ).num ys) := by
  simp [a,w,bytes,V2.list_splice,List.map_take,List.map_drop]

omit [Meaning] in
theorem atIndex {i : Int} (nonneg : 0 ≤ i) (lt : i < Seq.len xs) :
    (nth (Goal.default p (.Int .U8)) (bytes xs).children i).num = Seq.get xs i := by
  have bound : i.toNat < xs.length := by unfold Seq.len at lt; omega
  simp [nth,bytes,Seq.get,nonneg,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]

theorem typedBytes (valid : HostBuffers.BytesOK xs)
    (read : ρ (.free id byteSlice) = bytes xs) :
    (byteFacts (.var (.free id byteSlice))).holds p ρ := by
  rw [byteFacts,Term.holdsAll]
  intro d fit
  cases fit with
  | @math i =>
    simp only [Term.holdsImp,Term.holdsLe,Term.holdsLt,Term.valVar,Term.valInt,Term.valLen,
      Image.numInt,Valuation.with,reduceCtorEq,ite_false,ite_true,read]
    intro nonneg lt
    have bound : i < Seq.len xs := by simpa [Seq.len,bytes] using lt
    have fit := valid i nonneg bound
    simp only [Term.range,Term.holdsAnd,Term.holdsLe,Term.valInt,Term.valGet,Term.valVar,
      Valuation.with,reduceCtorEq,ite_false,ite_true,Image.numInt,read,atIndex nonneg bound]
    exact fit

theorem windowSound {X : Type} {c : Host.Call X} {obs : Host.Observe X} {z : Int}
    (facts : HostBuffers.Facts obs c xs ys fresh z)
    (first : (lo.val p ρ).num = (HostBuffers.span c xs).1)
    (last : (hi.val p ρ).num = (HostBuffers.span c xs).2)
    (before : old.val p ρ = bytes xs) (after : current.val p ρ = bytes ys)
    (result : (status.val p ρ).num = z) (read : ρ (.free id byteSlice) = bytes fresh) :
    ∀ t ∈ windowTerms old current status lo hi (.var (.free id byteSlice)), t.holds p ρ := by
  have window : (Term.var (.free id byteSlice)).val p ρ = bytes fresh := read
  have write := spliceValue (lo := lo) (hi := hi) before window
  have len (v : Term) (zs : List Int) (h : v.val p ρ = bytes zs) :
      (v.len.val p ρ).num = Seq.len zs := by simp [h,bytes,Seq.len]
  have valid : ((Term.le (.int 0) lo).and ((lo.le hi).and (hi.le (.len old)))).holds p ρ ↔
      HostBuffers.Guard xs (HostBuffers.span c xs) := by
    simp only [Term.holdsAnd,Term.holdsLe,first,last,len old xs before,
      Term.valInt,Image.numInt,HostBuffers.Guard]
  simp only [windowTerms,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp]
  refine ⟨typedBytes facts.fresh read,?_,?_,?_⟩
  · rw [Term.holdsImp,valid,Term.holdsEq,Term.valLen,Term.valBin,window,first,last]
    intro ok
    have length := (facts.splice ok).1
    simp [numeric,bytes,Seq.len] at length ⊢
    exact length
  · rw [Term.holdsImp,valid,Term.holdsEq,write,after,first,last]
    exact fun ok => congrArg bytes (facts.splice ok).2
  · rintro t rfl
    rw [Term.holdsImp,Term.holdsNot,valid]
    intro bad
    obtain ⟨same,neg⟩ := facts.invalid bad
    simp [invalidFrame,after,before,result,same,neg]

#print axioms windowSound
end Makoto.S1.Raw.Full.HostQuestions
