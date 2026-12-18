import LocalCBucketEnd
import LocalCHashMemory

/-!
Storage used between the last candidate and lookup_end. The three
new locals are separate from each other and from every retained input.
Read-only inputs need no pairwise separation. A store initializes its
whole object, including when the old contents were uninitialized.
-/
namespace NativeProof.LocalCBucketEnd
open LocalCFrame (Action Memory Visible Region Cell covered window inside apart apart_iff
  initialized plan evaluate install)
open LocalCMove (Public Writable Readable)
open LocalCEvaluation (Inserts Eval Policy Files Event)
open LocalCImages (Code scalar)
open LocalCTest (word bytes)
open LocalCHash (octets octetSize decodeOctets wordWritable)
open LocalCBucket (Values)

inductive Place where
  | arg (i : Arg)
  | insert
  | len
  | cap
  deriving DecidableEq

structure Slots where
  loc : Values Arg
  insert : Nat
  ptr : Nat

def region (s : Slots) : Place → Region
  | .arg i => args s.loc i
  | .insert => ⟨s.insert,8⟩
  | .len => ⟨s.ptr+8,8⟩
  | .cap => ⟨s.ptr+16,8⟩

def dest (j : Place) := j = .arg .hit ∨ j = .arg .grows ∨ j = .arg .nextCap

abbrev Known := Place → Option Nat
def set (xs : Known) (j : Place) (x : Nat) : Known := fun i => if i = j then some x else xs i

structure Layout (v : Visible) (s : Slots) : Prop where
  visible : ∀ j, dest j → Public v (region s j).base (region s j).size
  separate : ∀ j i, dest j → i ≠ j → apart (region s i) (region s j) = true

structure State (v : Visible) (m : Memory) (s : Slots) (xs : Known) : Prop where
  layout : Layout v s
  space : ∀ j, dest j → Writable m (region s j).base (region s j).size
  get : ∀ i x, xs i = some x → word v m (region s i).base (region s i).size = some x

def action (r : Region) (x : Nat) : Action := .store r.base (octets r.size x)

def save (r : Region) (x : Nat) : Code := .access (action r x) fun _ => .done ()

def saved (m : Memory) (r : Region) (x : Nat) :=
  install m (action r x) (plan (action r x) [])

def wrote (r : Region) (x : Nat) := Event.access (action r x) (plan (action r x) [])

variable {m : Memory} {v : Visible} {s : Slots} {xs : Known} {r : Region}
  {x addr size : Nat} {j i : Place}

theorem saveInserted (pub : Public v r.base r.size) (n : Nat) :
    Inserts v (save r n) (save r n) := by
  apply Inserts.access _ (fun _ => .done)
  simp [LocalCFrame.permit, action, LocalCFrame.source, LocalCFrame.target, octetSize,
    covered, List.all_eq_true, List.mem_range]
  exact pub

theorem saveEval (p : Policy) (f : Files) (n : Nat) (space : Writable m r.base r.size) :
    Eval p (save r n) m f () (saved m r n) f [wrote r n] := by
  have valid : evaluate m (action r n) = some (plan (action r n) []) := by
    simp [evaluate, action, LocalCFrame.source, LocalCFrame.target, LocalCFrame.writable,
      LocalCFrame.legal, plan, octetSize, window]
    exact space
  exact .access valid .done

theorem readBack (pub : Public v r.base r.size) (fits : x < 256 ^ r.size) :
    word v (saved m r x) r.base r.size = some x := by
  have same : window (saved m r x) r = (octets r.size x).map Cell.byte := by
    apply List.ext_getElem
    · simp [window, octetSize]
    · intro i hi _
      simp [window] at hi
      simp [window, saved, install, action, LocalCFrame.target, inside, octetSize,
        plan, hi]
  have visible : covered v r true = true := by
    simp only [covered, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact pub
  have idByte : LocalCFrame.value ∘ Cell.byte = id := rfl
  simp only [word, bytes, show (⟨r.base,r.size⟩ : Region) = r by rfl]
  simp [same, visible, List.all_eq_true, initialized, idByte, decodeOctets _ _ fits]

private theorem unchanged {q : Region} (h : apart q r = true) (m : Memory) (x : Nat)
    (k : Nat) (hk : k < q.size) : saved m r x (q.base+k) = m (q.base+k) := by
  have free := (apart_iff q r).mp h (q.base+k) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩
  simp only [saved, install, action, LocalCFrame.target, octetSize]
  exact if_neg free

theorem State.update (st : State v m s xs) (target : dest j)
    (fits : x < 256 ^ (region s j).size) :
    State v (saved m (region s j) x) s (set xs j x) := by
  have read : word v (saved m (region s j) x) (region s j).base (region s j).size = some x :=
    readBack (st.layout.visible j target) fits
  refine ⟨st.layout,?_,?_⟩
  · intro i dst
    by_cases eq : i = j
    · subst i
      exact wordWritable read
    · intro k hk
      rw [unchanged (st.layout.separate j i target eq) _ _ _ hk]
      exact st.space i dst k hk
  · intro i y got
    by_cases eq : i = j
    · subst i
      simp [set] at got
      exact got ▸ read
    · have same : window (saved m (region s j) x) (region s i) = window m (region s i) := by
        apply List.ext_getElem
        · simp [window]
        · intro k hk _
          simp [window] at hk ⊢
          exact unchanged (st.layout.separate j i target eq) m x k hk
      have old := st.get i y ((if_neg eq).symm.trans got)
      simpa only [word, bytes, same] using old

theorem initializedWord (read : word v m addr size = some x) :
    Readable m addr size ∧ scalar m addr size = x := by
  unfold word bytes at read
  split at read
  · rename_i success
    have live := (Bool.and_eq_true_iff.mp success).2
    simp [window] at live
    refine ⟨?_, Option.some.inj read⟩
    intro k hk
    have cell := live k hk
    cases eq : m (addr+k) <;> simp [eq, initialized] at cell ⊢
  · contradiction

run_cmd do
  checkNativeProofAxioms ``saveInserted
  checkNativeProofAxioms ``saveEval
  checkNativeProofAxioms ``readBack
  checkNativeProofAxioms ``State.update
  checkNativeProofAxioms ``initializedWord

end NativeProof.LocalCBucketEnd
