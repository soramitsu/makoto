import LocalCRecordInput

/-!
A bounded search of the input block registry. The first call can
have at most two live allocations. Every iteration reads live, then
the reached pointer. The terminal CHECK reads live again. The size
comparisons in owner_of are distinct evaluations. The parameters and
non-escaping local search index are represented by values.
-/
namespace NativeProof.LocalCRecord
open LocalCFrame (Visible Memory)
open LocalCCandidate (Fields metadata)
open LocalCTest (Read Twin word loadWord scalar_kept val_loadWord)

def address (i : Nat) := 896 + 40*i

def checkIndex (i : Nat) : Read Nat :=
  (loadWord .program 864 8).seq fun live =>
    if i < live then .done (address i) else .fail

def find (ptr i : Nat) : Nat → Read Nat
  | 0 => (loadWord .program 864 8).seq fun live =>
      if i < live then .fail else checkIndex i
  | n+1 => (loadWord .program 864 8).seq fun live =>
      if i < live then
        (loadWord .program (address i) 8).seq fun actual =>
          if actual ≠ ptr then find ptr (i+1) n else checkIndex i
      else checkIndex i

def identity (w : Fields) (a : Nat) : Read Nat :=
  if w.len ≤ w.cap then
    (loadWord .program (a+8) 8).seq fun size =>
      if w.cap = size then
        (loadWord .program (a+8) 8).seq fun again =>
          if again ≤ 8 then loadWord .program (a+16) 8 else .fail
      else .fail
  else .fail

def owner (w : Fields) : Read Nat :=
  if w.cap = 0 then
    if w.len = 0 ∧ w.ptr = 0 then .done 0 else .fail
  else (find w.ptr 0 2).seq (identity w)

def key (w : Fields) : Read Nat :=
  (loadWord .program 6984 8).seq fun drops =>
    if drops = 0 then owner w else .fail

variable {v : Visible} {m : Memory} {count insert i addr : Nat}

private theorem retain (a : Nat) (cont : Nat → Read Nat)
    (ok : ∀ n, Twin v (cont n) (cont n)) :
    Twin v ((loadWord .program a 8).seq cont) ((loadWord .program a 8).seq cont) :=
  Twin.seq (scalar_kept (.load a 8)) (by rintro x _ rfl; exact ok x)

theorem checkTwin (i : Nat) : Twin v (checkIndex i) (checkIndex i) := by
  apply retain
  intro live
  split
  · exact Twin.ret rfl
  · exact Twin.stop

theorem findTwin (ptr i n : Nat) : Twin v (find ptr i n) (find ptr i n) := by
  induction n generalizing i with
  | zero =>
    rw [find]
    apply retain
    intro live
    split
    · exact Twin.stop
    · exact checkTwin _
  | succ n ih =>
    rw [find]
    apply retain
    intro live
    split
    · apply retain
      intro actual
      split
      · exact ih _
      · exact checkTwin _
    · exact checkTwin _

theorem ownerTwin (w : Fields) : Twin v (owner w) (owner w) := by
  unfold owner
  split
  · split
    · exact Twin.ret rfl
    · exact Twin.stop
  · apply Twin.seq (findTwin w.ptr 0 2)
    rintro a _ rfl
    unfold identity
    split
    · apply retain
      intro size
      split
      · apply retain
        intro again
        split
        · exact scalar_kept (.load (a+16) 8)
        · exact Twin.stop
      · exact Twin.stop
    · exact Twin.stop

theorem keyTwin (w : Fields) : Twin v (key w) (key w) := by
  apply retain
  intro drops
  split
  · exact ownerTwin _
  · exact Twin.stop

theorem found (env : Input v m count insert) (lt : i < count) :
    (find (8192+8*i) 0 2).val v m = some (address i) := by
  have upper := env.bound
  have first : 0 < count := by omega
  have block (j : Nat) (hj : j < count) :
      word v m (address j) 8 = some (8192+8*j) := env.blocks j hj
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [find,checkIndex,Read.val_seq,val_loadWord,env.live,first,block 0 first,Read.val]
  · simp [find,checkIndex,Read.val_seq,val_loadWord,env.live,first,lt,block 0 first,block 1 lt,
      Read.val]

theorem ownerValue (env : Input v m count insert) (ok : Descriptor v m count addr) :
    ∃ id, (owner (metadata m addr)).val v m = some id ∧ id ≤ 2 := by
  rcases ok with empty | ⟨j,n,lt,pos,hi,w,size,id⟩
  · exact ⟨0,by rw [empty]; rfl,by decide⟩
  · have upper := env.bound
    refine ⟨j+1,?_,by omega⟩
    rw [w,owner,if_neg (Nat.ne_of_gt pos),Read.val_seq,found env lt]
    simp [identity,address,Read.val_seq,val_loadWord,size,hi,id]

theorem keyValue (env : Input v m count insert) :
    ∃ id, (key (metadata m 24)).val v m = some id ∧ id ≤ 2 := by
  obtain ⟨id,got,bound⟩ := ownerValue env env.left
  exact ⟨id,by simp [key,Read.val_seq,val_loadWord,env.drops,got],bound⟩

run_cmd do
  checkNativeProofAxioms ``checkTwin
  checkNativeProofAxioms ``findTwin
  checkNativeProofAxioms ``ownerTwin
  checkNativeProofAxioms ``keyTwin
  checkNativeProofAxioms ``found
  checkNativeProofAxioms ``ownerValue
  checkNativeProofAxioms ``keyValue

end NativeProof.LocalCRecord
