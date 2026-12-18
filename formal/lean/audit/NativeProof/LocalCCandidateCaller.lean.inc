import LocalCCandidate
import LocalCBucketInit

/-!
The call lookup_candidate(at, &before.ptr[at].f0.f0). The first at is
new. The subscript still evaluates the original at and before.ptr, and
taking the address does not load either aggregate. All six orders of
the three scalar conversions preserve the relative order of the two
program reads. Both f0 offsets are zero, with a 48-byte entry stride.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Memory Visible Effect covered)
open LocalCEvaluation (Tree Ready Eval Inserts Policy Files Event necessary)
open LocalCTransferLog (Clock)
open LocalCImages (scalar)
open LocalCMove (Readable Public)
open LocalCGuardLog (Lookup effect)
open LocalCLookupIO (aggregate prefixInserts)
open LocalCTest (Permutation Read word loadWord three scalar_kept scalar_added Twin)
open LocalCMoveArgs (Emits triple loads)

variable {v : Visible} {m : Memory} {c : Clock} {live : Bool}
  {before atSlot base index addr : Nat} {ord : Permutation} {o : Order}

def entry (base i : Nat) := base + i*48

def args (ord : Permutation) (before atSlot : Nat) (extra : Bool) : Read (Nat × Nat) :=
  let added := if extra then loadWord .probe atSlot 8 else .done 0
  three ord added (loadWord .program before 8) (loadWord .program atSlot 8)
    fun tag ptr i => .done (tag, entry ptr i)

def select (v : Visible) (k : Nat → Nat → Tree Effect) (x : Nat × Nat) : Tree Effect :=
  if covered v ⟨x.2,24⟩ true then k x.1 x.2 else .stop

def original (v : Visible) (ord : Permutation) (before atSlot : Nat) :=
  (args ord before atSlot false).emit v (select v (fun _ => aggregate))

def observed (v : Visible) (ord : Permutation) (before atSlot : Nat)
    (o : Order) (c : Clock) (live : Bool) :=
  (args ord before atSlot true).emit v (select v (candidate o c live))

def events (m : Memory) (ord : Permutation) (before atSlot addr : Nat) :=
  loads m (triple ord [] [before] [atSlot]) ++
    [Event.access (.load addr 24) (effect m addr 24)]

theorem callerInserts :
    Inserts v (original v ord before atSlot) (observed v ord before atSlot o c live) := by
  have twin : Twin v (args ord before atSlot false) (args ord before atSlot true)
      (fun x y => x.2 = y.2) := by
    unfold args
    apply Twin.three ord (scalar_added (.load atSlot 8)) (scalar_kept (.load before 8))
      (scalar_kept (.load atSlot 8))
    rintro _ _ _ _ _ _ _ rfl rfl
    exact Twin.ret rfl
  apply twin
  rintro ⟨_, a⟩ ⟨_, b⟩ (eq : a = b)
  subst b
  unfold select
  split
  · rename_i vis
    exact prefixInserts diagnosticInserts
      (.access (Bool.and_eq_true_iff.mpr ⟨vis,rfl⟩) fun _ => .done)
  · exact .stop

-- The added read has the same visibility, memory effect and return value
-- as a load in the subscript, with no extra program event.
private theorem probe (idx : word v m atSlot 8 = some index) :
    Emits v m (loadWord .probe atSlot 8) index [] := by
  intro _ t p f y u g es k eq rest
  have run := Emits.wordLoad idx k eq rest
  simp only [loadWord, LocalCTest.fetch, Read.seq, Read.emit] at run ⊢
  split at run
  · rename_i vis
    rw [if_pos vis]
    cases run with
    | access step next => exact .probe step next
  · cases run

private theorem emits (ord : Permutation) (idx : word v m atSlot 8 = some index)
    (ptr : word v m before 8 = some base) (extra : Bool) :
    Emits v m (args ord before atSlot extra) (if extra then index else 0, entry base index)
      (triple ord [] [before] [atSlot]) := by
  have first : Emits v m (if extra then loadWord .probe atSlot 8 else .done 0)
      (if extra then index else 0) [] := by
    cases extra
    · exact Emits.ret 0
    · exact probe idx
  rw [← List.append_nil (triple ord [] [before] [atSlot])]
  exact Emits.tripleOf ord first (Emits.wordLoad ptr) (Emits.wordLoad idx) (Emits.ret _)

theorem caller (p : Policy) (f : Files) (ord : Permutation) (o : Order)
    (ok : Lookup c live) (idx : word v m atSlot 8 = some index) (ptr : word v m before 8 = some base)
    (reached : index < 8) (pub : Public v (entry base index) 24)
    (head : Header m (entry base index)) (bytes : Payload m (entry base index)) :
    let a := entry base index
    let e := effect m a 24
    let es := events m ord before atSlot a
    let raw := original v ord before atSlot
    let measured := observed v ord before atSlot o c live
    Inserts v raw measured ∧ Ready p measured m f ∧
    Eval p raw m f e m f es ∧ Eval p measured m f e m (candidateOut p m f c index a) es := by
  have vis : covered v ⟨entry base index,24⟩ true = true := by
    simp [covered, List.all_eq_true, List.mem_range]
    exact pub
  have selected (k : Nat → Nat → Tree Effect) (i : Nat) :
      select v k (i, entry base index) = k i (entry base index) := if_pos vis
  obtain ⟨_,_,plain,measured⟩ := candidateSafe p f o ok (Nat.lt_trans reached (by decide)) pub head bytes
  have raw : Eval p (select v (fun _ => aggregate) (0, entry base index)) m f
      (effect m (entry base index) 24) m f
      [.access (.load (entry base index) 24) (effect m (entry base index) 24)] := by
    rw [selected]
    exact plain
  rw [← selected (candidate o c live) index] at measured
  have run := emits ord idx ptr true (select v (candidate o c live)) (fun _ _ => rfl) measured
  exact ⟨callerInserts, necessary callerInserts run,
    emits ord idx ptr false (select v (fun _ => aggregate)) (fun _ _ => rfl) raw, run⟩

-- The copied descriptor at before supplies the entry base and extent.
-- Only the first half of the selected entry is consumed by this call.
theorem fromBucket {bucket : Nat} (pub : Public v before 24) (source : Readable m bucket 24)
    (reached : index < (metadata m bucket).len) (limit : (metadata m bucket).len ≤ 8)
    (nonnull : (metadata m bucket).ptr ≠ 0) (aligned : (metadata m bucket).ptr % 8 = 0)
    (bound : (metadata m bucket).ptr + (metadata m bucket).len*48 < 2^64)
    (entries : Public v (metadata m bucket).ptr ((metadata m bucket).len*48)) :
    let w := metadata m bucket
    let after := LocalCAggregate.saved m bucket before
    let a := entry w.ptr index
    word v after before 8 = some w.ptr ∧ word v after (before+8) 8 = some w.len ∧
    index < 8 ∧ a ≠ 0 ∧ a % 8 = 0 ∧ a+24 < 2^64 ∧ Public v a 24 := by
  obtain ⟨ptr,len,_⟩ := LocalCBucket.beforeWords pub source
  dsimp only
  refine ⟨ptr,len,by omega,?_,?_,?_,?_⟩
  · unfold entry; omega
  · unfold entry; omega
  · unfold entry; omega
  · intro j hj
    rw [entry, Nat.add_assoc]
    exact entries _ (by omega)

run_cmd do
  checkNativeProofAxioms ``callerInserts
  checkNativeProofAxioms ``caller
  checkNativeProofAxioms ``fromBucket

end NativeProof.LocalCCandidate
