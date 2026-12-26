import DataCallNative
import HeapProof

/-! What `Asks` leaves to a proof. An operation with a published record
    requires what the clauses of this record say about its arguments. Ukehi
    emits a goal for each of these clauses. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false

variable {p : Program} {t ret : Ty} {op : HeapOp} {vs : List Value} {modes : List ParamMode} {tys : List Ty}

theorem wordSmall {v : Value} (ok : Has p false (.Int .Usize) v) : ∃ n, word v = some n ∧ n ≤ Heap.usizeMax := by
  cases ok with
  | gap no => cases no
  | number ok =>
    simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq] at ok
    refine ⟨_,if_pos ok.1,?_⟩
    simp only [Heap.usizeMax]
    omega

theorem vecSizes {c : Nat} {xs : List Value} (len : xs.length ≤ c ∧ c < 2^64) : (Heap.Vec.mk xs c).Wf :=
  ⟨len.1,by simp only [Heap.usizeMax]; omega⟩

theorem below {n : Nat} (small : n < 2^64) : n ≤ Heap.usizeMax := by simp only [Heap.usizeMax]; omega

/-- Arguments of the declared types are a well-formed call of `Heap`. -/
theorem requested (sig : profile t op = some (modes,tys,ret)) (len : vs.length = tys.length)
    (good : ∀ (i : Nat) v ty, vs[i]? = some v → tys[i]? = some ty → Has p false ty v) :
    ∃ c, request op vs = some c ∧ Heap.Contracts.tag c = op ∧ Heap.Contracts.Formed c := by
  have single : ∀ {a : Ty}, tys = [a] → ∃ v, vs = [v] ∧ Has p false a v := by
    rintro a rfl
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨v,rfl,good 0 _ _ rfl rfl⟩
  have pair : ∀ {a b : Ty}, tys = [a,b] → ∃ v w, vs = [v,w] ∧ Has p false a v ∧ Has p false b w := by
    rintro a b rfl
    rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨_,_⟩⟩⟩ <;> simp at len
    exact ⟨v,w,rfl,good 0 _ _ rfl rfl,good 1 _ _ rfl rfl⟩
  have triple : ∀ {a b c : Ty}, tys = [a,b,c] → ∃ v w x, vs = [v,w,x] ∧ Has p false a v ∧ Has p false b w ∧ Has p false c x := by
    rintro a b c rfl
    rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨_,_⟩⟩⟩⟩ <;> simp at len
    exact ⟨v,w,x,rfl,good 0 _ _ rfl rfl,good 1 _ _ rfl rfl,good 2 _ _ rfl rfl⟩
  cases op <;> simp only [profile,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at sig <;> obtain ⟨rfl,rfl,rfl⟩ := sig
  case VecNew => obtain rfl := List.length_eq_zero_iff.mp len; exact ⟨_,rfl,rfl,trivial⟩
  case VecPush => obtain ⟨_,_,rfl,a,_⟩ := pair rfl; obtain ⟨_,_,_,rfl,size,_⟩ := vecOf a; exact ⟨_,rfl,rfl,vecSizes size⟩
  case VecPop | VecCapacity => obtain ⟨_,rfl,a⟩ := single rfl; obtain ⟨_,_,_,rfl,size,_⟩ := vecOf a; exact ⟨_,rfl,rfl,vecSizes size⟩
  case VecInsert =>
    obtain ⟨_,_,_,rfl,a,b,_⟩ := triple rfl
    obtain ⟨_,_,_,rfl,size,_⟩ := vecOf a
    obtain ⟨n,is,small⟩ := wordSmall b
    refine ⟨_,by simp only [request,is,Option.map_some]; rfl,rfl,?_⟩
    exact ⟨vecSizes size,small⟩
  case VecRemove | VecSwapRemove | VecTruncate =>
    obtain ⟨_,_,rfl,a,b⟩ := pair rfl
    obtain ⟨_,_,_,rfl,size,_⟩ := vecOf a
    obtain ⟨n,is,small⟩ := wordSmall b
    refine ⟨_,by simp only [request,is,Option.map_some]; rfl,rfl,?_⟩
    exact ⟨vecSizes size,small⟩
  case VecExtendFromSlice =>
    obtain ⟨_,_,rfl,a,b⟩ := pair rfl
    obtain ⟨_,_,_,rfl,size,_⟩ := vecOf a
    obtain ⟨_,rfl,small,_⟩ := arrayOf b
    exact ⟨_,rfl,rfl,vecSizes size,below small⟩
  case VecReverse => obtain ⟨_,rfl,a⟩ := single rfl; obtain ⟨_,rfl,small,_⟩ := arrayOf a; exact ⟨_,rfl,rfl,below small⟩
  case SliceSwap =>
    obtain ⟨_,_,_,rfl,a,b,c⟩ := triple rfl
    obtain ⟨_,rfl,size,_⟩ := arrayOf a
    obtain ⟨n,is,small⟩ := wordSmall b
    obtain ⟨m,also,low⟩ := wordSmall c
    refine ⟨_,by simp only [request,is,also]; rfl,rfl,?_⟩
    exact ⟨below size,small,low⟩
  case MemReplace | MemSwap => obtain ⟨_,_,rfl,_⟩ := pair rfl; exact ⟨_,rfl,rfl,trivial⟩

/-- What `Asks` says about an operation follows from the clauses of the
    published record, read in the arguments. -/
theorem published {s : String} {f : Func} (sig : profile t op = some (modes,tys,ret)) (len : vs.length = tys.length)
    (good : ∀ (i : Nat) v ty, vs[i]? = some v → tys[i]? = some ty → Has p false ty v)
    (record : Heap.Contracts.record t s op = some f)
    (holds : ∀ c, request op vs = some c → Heap.Contracts.clauses (Heap.Contracts.entry c) f.requires) :
    permits op vs = true := by
  obtain ⟨c,is,same,formed⟩ := requested sig len good
  subst same
  exact permitsPre is ((Heap.Contracts.requires_iff record).mp ⟨formed,holds c is⟩)

#print axioms requested
#print axioms published
end Makoto.S1.Raw.Full.Calls
