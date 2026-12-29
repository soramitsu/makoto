import DataCallLocalContexts
import DataGoalCall

/-! Heap rows over the actual caller's terms. The ordinary Goal carrier
    describes slices and arrays, but has no Vec constructor. Keep vector
    length and capacity as separate integer observations of the first
    argument. No inequality on those observations is assumed. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Measures where
  size : Term
  capacity : Term

/-- Reconstruct the ordered rows of each published, demanding operation.
    The vector payload of a push has no role in its precondition. -/
def rows (p : Program) (f g : Func) (σ : Sym) (d : Measures) :
    HeapOp → List Arg → Option (List Term)
  | .VecPush,[.Mut _,.Value _] => some [.bin .lt d.size d.capacity]
  | .VecRemove,[.Mut _,a] => do
    let i ← passes p f σ g 1 .Value a
    return [.bin .lt i d.size]
  | .VecExtendFromSlice,[.Mut _,a] => do
    let src ← passes p f σ g 1 .Ref a
    return [.bin .le (.bin .add d.size (.len src)) d.capacity]
  | .SliceSwap,args => do
    let [dst,i,j] ← Goal.passed p f σ g 0 g.params args | none
    return [.bin .lt i (.len dst),.bin .lt j (.len dst)]
  | _,_ => none

variable [Meaning] {p : Program} {f g row : Func} {σ : Sym} {ρ : Valuation}
  {s t : Store} {q : Place} {d : Measures} {xs ys vs : List Value} {v x y : Value}
  {cap i j : Nat} {id : Option Nat} {op : HeapOp} {args : List Arg} {rs : List Term}
  {looks : Loans} {back : Targets} {ty : Ty} {spelling : String} {c : Heap.Call Value}

/-- The capacity is used only in the two rows that can grow a vector. -/
def Measures.Agree (d : Measures) (p : Program) (ρ : Valuation) (s : Store)
    (op : HeapOp) (args : List Arg) : Prop :=
  op ≠ .SliceSwap → ∀ q rest id cap xs, args = .Mut q :: rest →
    Full.view s q false = some (.node (.vec id cap) xs) →
    d.size.val p ρ = .int xs.length ∧ (op ≠ .VecRemove → d.capacity.val p ρ = .int cap)

/-- A vector loan cannot be a slice of elements. It punches a hole at a
    single path, retaining the simulation of the other caller terms. -/
theorem vectorLoan {slice : Bool} (h : Firm p f ρ σ.cur s)
    (loan : Full.take s q slice = some (.node (.vec id cap) xs,t)) :
    Full.view s q false = some (.node (.vec id cap) xs) ∧ Firm p f ρ σ.cur t := by
  unfold Full.take at loan
  split at loan
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at loan
    obtain ⟨w,_,_,_,_,_,_,_,eq,_⟩ := loan
    cases eq
  · rename_i plain
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Prod.exists] at loan
    obtain ⟨root,path,v,found,_,live,z,write,w,put,rfl,rfl⟩ := loan
    have no : partly q false = false := by
      cases slice
      · exact Bool.eq_false_iff.mpr plain
      · exact (plain rfl).elim
    obtain ⟨slot,walk⟩ := located found
    refine ⟨?_,h.hole slot (Static.reads walk) write put⟩
    simp [Full.view,no,load,found,live]

theorem indexValue {a : Term} (seen : Goal.Sees (a.val p ρ) v) (read : word v = some i) :
    (a.val p ρ).num = i := by
  unfold word at read
  split at read <;> try contradiction
  rename_i n
  split at read <;> try contradiction
  cases read
  obtain ⟨ds,eq,_,_⟩ := seesNode (l := .int n) rfl seen
  simp only [eq,Image.num,Int.toNat_of_nonneg (by assumption)]

theorem sliceSize {a : Term} (seen : Goal.Sees (a.val p ρ) (.node .array xs)) :
    (a.val p ρ).children.length = xs.length := by
  obtain ⟨_,eq,len,_⟩ := seesNode (l := .list) rfl seen
  rw [eq]
  exact len

omit [Meaning] in
theorem pair {a : Arg} {m : ParamMode} {e : Nat → Bool}
    (lent : lend p e s 0 [⟨0,.RefMut⟩,⟨1,m⟩] [.Mut q,a] = some (vs,looks,back,t)) :
    ∃ v x u left right, vs = [v,x] ∧ Full.take s q (e 0) = some (v,u) ∧
      pass p (e 1) u 1 m a = some (x,left,right,t) := by
  simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists] at lent
  obtain ⟨v,_,_,u,first,_,_,_,_,⟨x,left,right,t,next,_,_,_,_,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := lent
  simp only [pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists] at first
  obtain ⟨_,_,got,rfl,rfl,rfl,rfl⟩ := first
  exact ⟨_,_,_,_,_,rfl,got,next⟩

#print axioms vectorLoan
#print axioms pair
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
