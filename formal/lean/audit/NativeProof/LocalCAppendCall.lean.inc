import LocalCAppendInputs
import LocalCPrepareReport

/-!
The generated call uses the same two argument objects as lookup.
The registry, incoming IDs and refusal index survive the search and
the initialization of request, bucket_id and inside.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare
open LocalCTest (word)
open LocalCInput (put)
open LocalCLookupIO (seq)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

def Preserved (m u : Memory) :=
  ∀ j, (24 ≤ j ∧ j < 48) ∨ (64 ≤ j ∧ j < 160) ∨ (216 ≤ j ∧ j < 224) ∨
    (256 ≤ j ∧ j < 880) ∨ (888 ≤ j ∧ j < 7032) ∨ 7048 ≤ j → u j = m j

variable {v : Visible} {m u t : Memory} {a i r : Nat} {key val bs : List Byte}

theorem keptObject (same : Preserved m u) (atArg : a = 24 ∨ a = 7008)
    (idx : i < 2) (obj : Object v m i a bs) : Object v u i a bs := by
  have header : Same m u a 24 := fun _ _ => same _ (by omega)
  have payload : LocalCHash.Same m u (address i bs) bs.length := by
    intro j hj
    have pos : bs ≠ [] := by intro nil; simp [nil] at hj
    apply same
    rw [address,if_neg pos]
    unfold heap
    omega
  have fields := LocalCEntry.sameFields header
  refine ⟨header.live obj.live, fields.trans obj.fields, payload.readable obj.bytes,
    ?_,obj.limit,fun pos => (obj.reg pos).keep ?_⟩
  · refine Eq.trans ?_ obj.value
    unfold LocalCDecision.data
    rw [fields,obj.fields,payload.image]
  · intro j hj
    apply same
    unfold block
    omega

theorem Arguments.after (before : Arguments v m key val r)
    (map : Mapped m u) (same : Preserved m u) : Arguments v u key val r := by
  have keep {b n : Nat} (ok : (216 ≤ b ∧ b+n ≤ 224) ∨ (256 ≤ b ∧ b+n ≤ 880) ∨
      (888 ≤ b ∧ b+n ≤ 7032) ∨ 7048 ≤ b) : Same m u b n :=
    fun _ _ => same _ (by omega)
  refine ⟨⟨before.counts.s.after map,(keep (by decide)).wordAt before.counts.live,
    (keep (by decide)).wordAt before.counts.serial,(keep (by decide)).wordAt before.counts.tick⟩,
    keptObject same (by decide) (by decide) before.left,
    keptObject same (by decide) (by unfold used;split <;> decide) before.right,
    (keep (by decide)).wordAt before.keyID,(keep (by decide)).wordAt before.valID,
    (keep (by decide)).wordAt before.flag,(keep (by decide)).wordAt before.attempt,?_,?_,
    keepGrant before.grant (keep (by decide))⟩
  · intro j hj
    exact (same _ (by omega)).trans (before.table j hj)
  · intro j hj
    exact (same _ (by omega)).trans (before.owners j hj)

theorem Arguments.bound (h : Arguments v m key val r) : count key val ≤ 2 := by
  unfold count used
  split <;> split <;> decide

theorem sameAnswer {hit grow cap : Nat} (answer : Answer v m key hit grow cap)
    (keep : Same m u 0 240) : Answer v u key hit grow cap := by
  have atWord {b n : Nat} (ok : b+n ≤ 240) : Same m u b n :=
    fun j hj => by simpa only [Nat.zero_add] using keep (b+j) (by omega)
  exact ⟨(atWord (by decide)).wordAt answer.selected,(atWord (by decide)).wordAt answer.chain,
    (atWord (by decide)).wordAt answer.pos,(atWord (by decide)).wordAt answer.found,
    (atWord (by decide)).wordAt answer.growth,(atWord (by decide)).wordAt answer.capacity⟩

def setup (v : Visible) :=
  seq (assign v 7040 0) (seq (assign v 7032 0) (put v 880 [1,0,0,0]))

structure Call (v : Visible) (m : Memory) (key val : List Byte) (r : Nat) : Prop where
  args : Arguments v m key val r
  lookup : Answer v m key 0 1 1
  active : word v m 880 4 = some 1
  clear : word v m 7032 8 = some 0
  bucket : word v m 7040 8 = some 0

theorem setupRun (p : Policy) (args : Arguments v m key val r) (lookup : Answer v m key 0 1 1) :
    ∃ u, Run v p (setup v) m u ∧ Call v u key val r := by
  obtain ⟨b,id,first⟩ := assigned p args.counts.s (a := 7040) (x := 0) (by decide) (by decide)
  have env := args.counts.s.after first.map
  obtain ⟨c,req,second⟩ := assigned p env (a := 7032) (x := 0) (by decide) (by decide)
  have alloc := env.after second.map
  obtain ⟨u,set,w⟩ := putRun p alloc 880 [1,0,0,0] (by decide)
  have unchanged (j : Nat) (h : (j < 880 ∨ 884 ≤ j) ∧ (j < 7032 ∨ 7048 ≤ j)) :
      u j = m j := by
    rw [w.frame,second.frame,first.frame]
    all_goals simp only [inside,List.length_cons,List.length_nil] <;> omega
  have live : LocalCMove.Readable u 880 4 := w.live
  have scalar := w.bytes
  have got : word v u 880 4 = some 1 := by
    rw [LocalCAggregate.publicWord (alloc.pub (by decide)) live]
    unfold LocalCImages.scalar
    change (LocalCFrame.window u ⟨880,4⟩).map LocalCFrame.value = [1,0,0,0] at scalar
    rw [scalar]
    rfl
  have fixed {b : Nat} (lo : 7032 ≤ b) : Same c u b 8 := w.same (by right;change 884 ≤ b;omega)
  refine ⟨u,id.thenDo (req.thenDo set),args.after (first.map.trans (second.map.trans (mapped w))) ?_,
    sameAnswer lookup ?_,got,(fixed (by decide)).wordAt second.got,
    (fixed (by decide)).wordAt ((second.keep (by decide)).wordAt first.got)⟩
  · intro j h
    exact unchanged j (by omega)
  · intro j hj
    exact unchanged _ (by omega)

run_cmd do
  checkNativeProofAxioms ``keptObject
  checkNativeProofAxioms ``Arguments.after
  checkNativeProofAxioms ``Arguments.bound
  checkNativeProofAxioms ``sameAnswer
  checkNativeProofAxioms ``setupRun

end NativeProof.LocalCAppend
