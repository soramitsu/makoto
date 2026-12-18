import LocalCLookupFinish

/-!
One representative ABI address assignment. Lookup locals, the array
of four descriptors and the four owner records occupy the low interval.
Only live storage is required there. Initialization of fields that are
read must be proved separately. Empty vectors have no allocated range.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Byte Memory Visible)
open LocalCMove (Public Readable Writable)
open LocalCCandidate (metadata)
open LocalCDecision (data)
open LocalCLookup (Locals Free Key Tail)
open LocalCSearch (Outside)
open LocalCTest (word)
open LocalCBucketEnd (dest region)

def x : Locals := ⟨⟨8,16,24⟩,⟨256,48,64,160⟩,184,192,216,224,228,232⟩

structure Input (v : Visible) (m : Memory) (ptr insert : Nat) (bs : List Byte) : Prop where
  pub : Public v 0 864
  space : Writable m 0 864
  flag : word v m 216 8 = some insert
  live : Readable m 24 24
  fields : metadata m 24 = ⟨ptr,bs.length,bs.length⟩
  limit : bs.length ≤ 8
  bound : ptr + bs.length < 2^64
  empty : bs = [] → ptr = 0
  allocated : bs ≠ [] → 864 ≤ ptr
  exposed : Public v ptr bs.length
  content : Readable m ptr bs.length
  value : data m 24 = bs

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected

variable {v : Visible} {m : Memory} {ptr insert a n : Nat} {bs : List Byte}

theorem visible (pub : Public v 0 864) (bound : a+n ≤ 864) : Public v a n := by
  intro i hi
  simpa using pub (a+i) (by omega)

theorem writable (live : Writable m 0 864) (bound : a+n ≤ 864) : Writable m a n := by
  intro i hi
  simpa using live (a+i) (by omega)

theorem outside (addr : 256 ≤ a ∨ (a = 0 ∧ n = 0)) : Free x a n ∧ Outside x.scan a n := by
  simp only [Free,Outside,LocalCHash.Apart,LocalCHash.Outside,
    LocalCHash.Separate,LocalCAggregate.Separate,Locals.scan,x]
  omega

theorem Input.query (key : Input v m ptr insert bs) : Key v m x 24 := by
  have shape : 256 ≤ ptr ∨ (ptr = 0 ∧ bs.length = 0) := by
    by_cases h : bs = []
    · exact .inr ⟨key.empty h,by rw [h]; rfl⟩
    · exact .inl (Nat.le_trans (by decide) (key.allocated h))
  obtain ⟨free,out⟩ := outside shape
  refine ⟨⟨⟨by decide,by decide,by decide,key.live,?_⟩,visible key.pub (by decide),
    ⟨?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  · rw [key.fields]
    exact ⟨key.limit,rfl,by change bs.length = 0 ∨ ptr ≠ 0; omega⟩
  · rw [key.fields]; exact key.bound
  · rw [key.fields]; exact key.content
  · rw [key.fields]; exact key.exposed
  · simp only [Outside,LocalCAggregate.Separate,LocalCHash.Separate]; decide
  · rw [key.fields]; exact out
  · simp only [Free,LocalCHash.Apart,LocalCHash.Outside,
      LocalCHash.Separate,LocalCAggregate.Separate]; decide
  · rw [key.fields]; exact free

theorem Input.hash (key : Input v m ptr insert bs) : LocalCHash.Entry v m x.hash := by
  have q := key.query.vector
  exact ⟨q.head,q.pay,q.pub,q.exposed,⟨visible key.pub (by decide),visible key.pub (by decide),
    writable key.space (by decide),writable key.space (by decide)⟩,
    ⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
    by unfold LocalCHash.Separate; decide,key.query.head.1.1,key.query.bytes.1.1⟩

theorem Input.slot (key : Input v m ptr insert bs) :
    x.slot m = (LocalCHash.bucket bs).val := by
  unfold Locals.slot LocalCHash.selected
  change (LocalCHash.bucket (data m 24)).val = _
  rw [key.value]

theorem index (m : Memory) : x.slot m < 4 := (LocalCHash.selected m x.hash).isLt

theorem owner (m : Memory) : 256 ≤ x.ptr m ∧ x.ptr m + 24 ≤ 864 := by
  have limit := index m
  change 256 ≤ 256 + x.slot m * 152 ∧ 256 + x.slot m * 152 + 24 ≤ 864
  omega

private theorem dstRange (m : Memory) {j : LocalCBucketEnd.Place} (hj : dest j) :
    let r := region (x.exit m) j
    r.base + r.size ≤ 864 ∧ Free x r.base r.size ∧ Outside x.scan r.base r.size := by
  rcases hj with rfl | rfl | rfl
  all_goals simp only [region, Locals.exit, LocalCBucketEnd.args, LocalCBucketEnd.width,
    Free, Outside, LocalCHash.Apart, LocalCHash.Outside, LocalCHash.Separate,
    LocalCAggregate.Separate] <;> decide

theorem layout (pub : Public v 0 864) : LocalCBucketEnd.Layout v (x.exit m) := by
  constructor
  · exact fun _ hj => visible pub (dstRange m hj).1
  intro j i hj hne
  have start := (owner m).1
  rcases hj with rfl | rfl | rfl
  all_goals cases i
  all_goals try rename_i i; cases i
  all_goals try contradiction
  all_goals
    simp only [LocalCFrame.apart,decide_eq_true_eq,region,Locals.exit,
      LocalCBucketEnd.args,LocalCBucketEnd.width,Locals.loc,x] at start ⊢
    omega

theorem Input.tail (key : Input v m ptr insert bs) (bound : (x.info m).cap ≤ 8) :
    Tail v m x insert := by
  refine ⟨layout key.pub,?_,?_,key.flag,?_,?_,?_,bound⟩
  · exact fun _ hj => ⟨writable key.space (dstRange m hj).1, (dstRange m hj).2⟩
  · simp only [Outside,LocalCHash.Separate,LocalCAggregate.Separate]; decide
  · simp only [Free,LocalCHash.Apart,LocalCHash.Outside,LocalCHash.Separate,
      LocalCAggregate.Separate]; decide
  · simp only [Outside,LocalCHash.Separate,LocalCAggregate.Separate]; decide
  · exact (outside (a := x.ptr m + 16) (n := 8)
      (.inl (Nat.le_trans (owner m).1 (Nat.le_add_right _ _)))).2

run_cmd do
  checkNativeProofAxioms ``visible
  checkNativeProofAxioms ``writable
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``Input.query
  checkNativeProofAxioms ``Input.hash
  checkNativeProofAxioms ``Input.slot
  checkNativeProofAxioms ``index
  checkNativeProofAxioms ``owner
  checkNativeProofAxioms ``layout
  checkNativeProofAxioms ``Input.tail

end NativeProof.LocalCEntry
