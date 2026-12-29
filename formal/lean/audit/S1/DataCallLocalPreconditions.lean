import DataCallLocalMeasures

/-! A term-by-term interpretation of all published demanding heap
    preconditions at the request formed by the actual loan. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {f g row : Func} {σ : Sym} {ρ : Valuation}
  {s t : Store} {q : Place} {d : Measures} {xs ys vs : List Value} {v x y : Value}
  {cap i j : Nat} {id : Option Nat} {op : HeapOp} {args : List Arg} {rs : List Term}
  {looks : Loans} {back : Targets} {ty : Ty} {spelling : String} {c : Heap.Call Value}

/-- In both directions, at this very loan, including calls with projected
    destinations. The result is about the complete decoded requires list. -/
theorem exactClauses (h : Firm p f ρ σ.cur s)
    (record : Heap.Contracts.record ty spelling op = some row)
    (params : row.params = g.params) (pre : row.requires = g.requires)
    (made : rows p f g σ d op args = some rs) (seen : d.Agree p ρ s op args)
    (lent : lend p (elems p g) s 0 g.params args = some (vs,looks,back,t))
    (asked : request op vs = some c) :
    (∀ r ∈ rs, r.holds p ρ) ↔ Heap.Contracts.clauses (Heap.Contracts.entry c) g.requires := by
  rw [← pre]
  cases op <;> try contradiction
  case VecPush =>
    cases record
    unfold rows at made
    split at made <;> try contradiction
    cases made
    rw [← params] at lent
    obtain ⟨v,x,u,_,_,rfl,took,_⟩ := pair lent
    unfold request at asked
    split at asked <;> try contradiction
    rename_i eq
    cases eq
    cases asked
    obtain ⟨found,_⟩ := vectorLoan h took
    obtain ⟨size,cap⟩ := seen (by decide) _ _ _ _ _ rfl found
    simp only [List.forall_mem_singleton,Term.holdsLt,size,cap (by decide),Image.numInt]
    simp only [Int.ofNat_lt]
    exact ⟨fun u => ⟨u,trivial⟩,fun u => u.1⟩
  case VecRemove =>
    cases record
    unfold rows at made
    split at made <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨index,ok,rfl⟩ := made
    rw [← params] at lent
    obtain ⟨v,x,u,_,_,rfl,took,second⟩ := pair lent
    unfold request at asked
    split at asked <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.map_eq_some_iff] at asked
    obtain ⟨i,read,rfl⟩ := asked
    obtain ⟨found,firm⟩ := vectorLoan h took
    have size := (seen (by decide) _ _ _ _ _ rfl found).1
    have value := indexValue (passSees firm ok second).1 read
    simp only [List.forall_mem_singleton,Term.holdsLt,value,size,Image.numInt]
    simp only [Int.ofNat_lt]
    exact ⟨fun u => ⟨u,trivial⟩,fun u => u.1⟩
  case VecExtendFromSlice =>
    cases record
    unfold rows at made
    split at made <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨src,ok,rfl⟩ := made
    rw [← params] at lent
    obtain ⟨v,x,u,_,_,rfl,took,second⟩ := pair lent
    unfold request at asked
    split at asked <;> try contradiction
    rename_i eq
    cases eq
    cases asked
    obtain ⟨found,firm⟩ := vectorLoan h took
    obtain ⟨size,cap⟩ := seen (by decide) _ _ _ _ _ rfl found
    have length := sliceSize (passSees firm ok second).1
    simp only [List.forall_mem_singleton,Term.holdsLe,Term.valBin,size,cap (by decide),Term.valLen,
      length,Image.numInt,numeric]
    simp only [← Int.natCast_add,Int.ofNat_le]
    exact ⟨fun u => ⟨u,trivial⟩,fun u => u.1⟩
  case SliceSwap =>
    cases record
    simp only [rows,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
    obtain ⟨_,terms,made⟩ := made
    split at made <;> try contradiction
    cases made
    unfold request at asked
    split at asked <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at asked
    obtain ⟨i,left,j,right,rfl⟩ := asked
    have same := (lentSees h terms lent).2.1
    have length := sliceSize (same 0 _ _ rfl rfl)
    have a := indexValue (same 1 _ _ rfl rfl) left
    have b := indexValue (same 2 _ _ rfl rfl) right
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,Term.holdsLt,
      Term.valLen,length,a,b,Image.numInt]
    simp only [Int.ofNat_lt]
    rfl

#print axioms exactClauses
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
