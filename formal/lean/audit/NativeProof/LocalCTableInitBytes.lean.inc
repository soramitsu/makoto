import LocalCLookupIO

/-!
Aggregate operations in the constructor of the four-bucket table.
The target ABI assigns 24 contiguous bytes to a vector, uses an
all-zero representation of its null pointer and has no padding in
the two wrappers. Compound literals are modeled as aggregate values.
A named object used as a value requires a retained aggregate load.
-/
namespace NativeProof.LocalCTableInit
open LocalCFrame (Visible Memory Byte target permit evaluate install plan inside window value)
open LocalCMove (Readable Writable Public)
open LocalCEvaluation (Tree Policy Files Event Inserts Eval)
open LocalCLookupIO (seq appendEval load publicLoad)
open LocalCGuardLog (effect)

abbrev Code := Tree Unit

def Zero (m : Memory) (a n : Nat) := ∀ i, i < n → m (a+i) = .byte 0

def Fixed (m u : Memory) (a n : Nat) := ∀ j, (j < a ∨ a+n ≤ j) → u j = m j

def Produced (p : Policy) (m : Memory) (c : Code) (a n cost : Nat) :=
  ∃ u es, (∀ f, Eval p c m f () u f es) ∧ Zero u a n ∧ Fixed m u a n ∧ es.length = cost

def put (a n : Nat) (xs : List Byte) : Code :=
  if xs.length = n then .access (.store a xs) (fun _ => .done ()) else .stop

def clear (a n : Nat) := put a n (List.replicate n 0)

def copy (a b n : Nat) : Code := .access (.load a n) fun e => put b n e.reads

variable {v : Visible} {m u : Memory} {a b n k i h w : Nat} {p : Policy} {r s : Code}

theorem zeroReadable (zero : Zero m a n) : Readable m a n :=
  fun j hj => ⟨0,zero j hj⟩

theorem zeroWritable (zero : Zero m a n) : Writable m a n := by
  intro j hj
  rw [zero _ hj]
  nofun

theorem zeroReads (zero : Zero m a n) : (effect m a n).reads = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [effect,plan,window]
  · intro j _ hj
    simp [effect,plan,window] at hj ⊢
    simp [zero _ hj,value]

theorem portion (pub : Public v a n) (lo : a ≤ b) (hi : b+k ≤ a+n) : Public v b k := by
  intro j hj
  have got := pub (b+j-a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a ≤ b+j)] at got
  exact got

theorem space (free : Writable m a n) (lo : a ≤ b) (hi : b+k ≤ a+n) : Writable m b k := by
  intro j hj
  have got := free (b+j-a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a ≤ b+j)] at got
  exact got

theorem Fixed.later (same : Fixed m u a n) (free : Writable m (a+n) k) :
    Writable u (a+n) k := by
  intro j hj
  rw [same _ (Or.inr (by omega))]
  exact free _ hj

theorem Produced.extend (left : Produced p m r a n i)
    (right : ∀ t, Zero t a n → Fixed m t a n → Produced p t s (a+n) k h) :
    Produced p m (seq r s) a (n+k) (i+h) := by
  obtain ⟨t,es,first,init,before,nx⟩ := left
  obtain ⟨out,ns,last,more,after,ny⟩ := right t init before
  refine ⟨out,es ++ ns,fun f => appendEval (k := fun _ => s) (first f) (last f),
    ?_,?_,by rw [List.length_append,nx,ny]⟩
  · intro j hj
    by_cases ready : j < n
    · rw [after _ (Or.inl (by omega))]
      exact init j ready
    · have step := more (j-n) (by omega)
      rw [show a+n+(j-n) = a+j by omega] at step
      exact step
  · intro j outside
    rw [after _ (by omega),before _ (by omega)]

theorem putInserts (pub : Public v a n) (xs : List Byte) :
    Inserts v (put a n xs) (put a n xs) := by
  unfold put
  split
  · rename_i size
    apply Inserts.access _ (fun _ => .done)
    simp only [permit, LocalCFrame.source, target, size]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mp (publicLoad pub)).1⟩
  · exact .stop

theorem seqInserts (one : Inserts v r r) (two : Inserts v s s) :
    Inserts v (seq r s) (seq r s) := LocalCEvaluation.sequence one (fun _ => two)

theorem copyInserts (src : Public v a n) (dst : Public v b n) :
    Inserts v (copy a b n) (copy a b n) :=
  .access (publicLoad src) (fun e => putInserts dst e.reads)

theorem cleared (p : Policy) (free : Writable m a n) :
    Produced p m (clear a n) a n 1 := by
  let op := LocalCFrame.Action.store a (List.replicate n 0)
  let e := plan op []
  have wrote : evaluate m op = some e := by
    simp [op, e, evaluate, LocalCFrame.legal, LocalCFrame.source, target, LocalCFrame.writable,
      plan, window, List.all_eq_true]
    exact free
  rw [clear, put, if_pos (List.length_replicate ..)]
  refine ⟨install m op e,[Event.access op e],fun _ => .access wrote .done,?_,?_,rfl⟩
  · intro j hj
    simp [install,op,e,plan,target,inside,hj]
  · intro j h
    simp only [install,op,target,List.length_replicate]
    rw [if_neg (by simp only [inside]; omega)]

theorem copied (p : Policy) (zero : Zero m a n) (free : Writable m b n) :
    Produced p m (copy a b n) b n 2 := by
  obtain ⟨out,es,ran,init,same,cost⟩ := cleared p free
  obtain ⟨read,noWrite⟩ := load (zeroReadable zero)
  refine ⟨out,Event.access (.load a n) (effect m a n) :: es,?_,init,same,
    by rw [List.length_cons,cost]⟩
  intro f
  apply Eval.access read
  rw [noWrite,zeroReads zero]
  exact ran f

run_cmd do
  checkNativeProofAxioms ``zeroReadable
  checkNativeProofAxioms ``zeroWritable
  checkNativeProofAxioms ``zeroReads
  checkNativeProofAxioms ``portion
  checkNativeProofAxioms ``space
  checkNativeProofAxioms ``Fixed.later
  checkNativeProofAxioms ``Produced.extend
  checkNativeProofAxioms ``putInserts
  checkNativeProofAxioms ``seqInserts
  checkNativeProofAxioms ``copyInserts
  checkNativeProofAxioms ``cleared
  checkNativeProofAxioms ``copied

end NativeProof.LocalCTableInit
