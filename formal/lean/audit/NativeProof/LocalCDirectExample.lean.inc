import LocalCDirectBlock
import LocalCCandidateControls

/-!
A concrete admissible initial memory for the composed source theorem.
The key consists of one zero byte. Both candidates have length one.
The first byte is four, which has the same bucket as zero. The second
descriptor shares the query byte. Poisoning only the first byte makes
the candidate observer's input condition false.
-/
namespace NativeProof.LocalCLookup.Example
open LocalCFrame (Memory Visible Byte Cell)
open LocalCMove (Public Writable Readable)
open LocalCCandidate (metadata entry)
open LocalCDecision (data)
open LocalCSearch (Outside equal)
open LocalCBucketEnd (dest region)

def x : Locals := ⟨⟨8,16,24⟩,⟨256,48,64,160⟩,184,192,216,224,228,232⟩
def v : Visible := fun _ => true

def octet (i : Nat) : Byte :=
  if i = 24 ∨ i = 912 then 240
  else if i = 864 then 241
  else if i = 241 then 4
  else if i = 64 then 96
  else if i = 65 then 3
  else if i = 72 ∨ i = 80 ∨ i = 264 ∨ i = 272 then 2
  else if i = 32 ∨ i = 40 ∨ i = 216 ∨ i = 872 ∨ i = 880 ∨ i = 920 ∨ i = 928 then 1
  else 0

def m : Memory := fun i => .byte (octet i)
def poison : Memory := fun i => if i = 241 then .uninit else m i

private theorem visible (a n : Nat) : Public v a n := fun _ _ => rfl
private theorem writable (a n : Nat) : Writable m a n := fun _ _ h => by cases h
private theorem live (a n : Nat) : Readable m a n := fun _ _ => ⟨_,rfl⟩

theorem selection : x.slot m = 0 := by rfl
theorem bucket : x.info m = ⟨864,2,2⟩ := by rfl
theorem owner : x.ptr m = 256 := by rfl

private theorem query : Key v m x 24 := by
  have word : metadata m 24 = ⟨240,1,1⟩ := rfl
  refine ⟨⟨⟨by decide,by decide,by decide,live _ _,?_⟩,visible _ _,
    ⟨?_,live _ _⟩,visible _ _,?_,?_⟩,?_,?_⟩
  all_goals simp only [word, LocalCCandidate.Accept, Free, LocalCHash.Apart, LocalCHash.Outside,
    LocalCHash.Separate, LocalCAggregate.Separate, Outside, Locals.scan,x] <;> decide

private theorem candidate (a ptr : Nat) (valid : a = 864 ∧ ptr = 241 ∨ a = 912 ∧ ptr = 240)
    (word : metadata m a = ⟨ptr,1,1⟩) : Key v m x a := by
  rcases valid with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    refine ⟨⟨⟨by decide,by decide,by decide,live _ _,?_⟩,visible _ _,
      ⟨?_,live _ _⟩,visible _ _,?_,?_⟩,?_,?_⟩
    all_goals simp only [word, LocalCCandidate.Accept, Free, LocalCHash.Apart, LocalCHash.Outside,
      LocalCHash.Separate, LocalCAggregate.Separate, Outside, Locals.scan,x] <;> decide

private theorem hash : LocalCHash.Entry v m x.hash := by
  have q := query.vector
  exact ⟨q.head,q.pay,q.pub,q.exposed,⟨visible _ _,visible _ _,writable _ _,writable _ _⟩,
    ⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
    by unfold LocalCHash.Separate; decide,query.head.1.1,query.bytes.1.1⟩

private theorem table : LocalCHash.Tables v m x.hash x.storage 0 := by
  refine ⟨⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
    visible _ _,writable _ _,?_⟩,⟨by decide,by decide,by decide⟩,
    visible _ _,live _ _,?_,rfl,rfl,?_,?_,by decide,visible _ _,writable _ _,?_,?_,?_⟩
  all_goals simp only [LocalCHash.Apart,LocalCHash.Outside,LocalCHash.Separate,LocalCAggregate.Separate] <;> decide

theorem inputs : Entry v m x := by
  refine ⟨hash, by rw [selection]; exact table, query, ?_, by rw [bucket]; decide,
    ?_,?_,?_,?_,visible _ _,visible _ _,writable _ _,writable _ _,?_,?_,by decide,by decide,by decide⟩
  · rw [bucket]
    intro j hj
    change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact candidate 864 241 (by decide) rfl
    · exact candidate 912 240 (by decide) rfl
  all_goals simp only [owner,Free,Outside,LocalCHash.Apart,LocalCHash.Outside,
    LocalCHash.Separate,LocalCAggregate.Separate] <;> decide

theorem rejected : ¬ Entry v poison x := by
  intro env
  have info : x.info poison = ⟨864,2,2⟩ := rfl
  have rows := env.row
  rw [info] at rows
  obtain ⟨b,hb⟩ := (rows 0 (by decide)).vector.pay.live 0 (by decide)
  change Cell.uninit = .byte b at hb
  contradiction

private theorem layout : LocalCBucketEnd.Layout v (x.exit m) := by
  constructor
  · exact fun _ _ => visible _ _
  intro j i hj
  rcases hj with rfl | rfl | rfl
  all_goals cases i
  all_goals try rename_i i; cases i
  all_goals decide

theorem outputs : Tail v m x 1 := by
  refine ⟨layout,?_,?_,rfl,?_,?_,?_,by rw [bucket]; decide⟩
  · intro j hj
    rcases hj with rfl | rfl | rfl
    all_goals refine ⟨writable _ _, ?_⟩
    all_goals simp only [Free,Outside,LocalCHash.Apart,LocalCHash.Outside,
      LocalCHash.Separate,LocalCAggregate.Separate] <;> decide
  all_goals simp only [owner,Free,Outside,LocalCHash.Apart,LocalCHash.Outside,
    LocalCHash.Separate,LocalCAggregate.Separate] <;> decide

theorem collision : ¬ equal m x.scan 864 0 ∧ equal m x.scan 864 1 := by
  have first : data m 864 = [4] := rfl
  have queryByte : data m x.scan.q = [0] := rfl
  exact ⟨by change data m 864 ≠ data m x.scan.q; rw [first,queryByte]; decide, rfl⟩

def clock : LocalCTransferLog.Clock := ⟨2,0,false,false⟩
def diff (a b : UInt8) : Int := if a = b then 0 else if a < b then -1 else 1
def perm : LocalCTest.Permutation := ⟨0,1,false⟩
def schedule : Schedule :=
  ⟨⟨⟨false,perm⟩,⟨fun _ => false,fun _ => LocalCHash.labels,fun _ => rfl⟩,
    LocalCBucket.members, .refl _, ⟨perm,perm⟩⟩,
    fun _ => ⟨perm,⟨true,perm⟩,fun _ => perm,perm⟩, ⟨perm,perm⟩,
    LocalCBucketEnd.labels, .refl _, LocalCBucketEnd.fields, .refl _⟩

theorem aliased : (metadata m 912).ptr = (metadata m 24).ptr ∧ (metadata m 24).len = 1 :=
  ⟨rfl,rfl⟩

theorem poisonNotReady (p : LocalCEvaluation.Policy) (f : LocalCEvaluation.Files)
    (order : LocalCCandidate.Order) :
    ¬ LocalCEvaluation.Ready p (LocalCCandidate.candidate order clock true 0 864) poison f := by
  have ok : LocalCGuardLog.Lookup clock true :=
    ⟨⟨rfl, by decide, by decide, by decide⟩, by decide, rfl, rfl⟩
  intro ready
  have body := (LocalCCandidate.candidateCriterion (addr := 864) (m := poison)
    (index := 0) ok (by decide) (by decide) (by decide) (by decide) (by decide)).mp ready
  obtain ⟨b,hb⟩ := body.2.live 0 (by decide)
  change Cell.uninit = .byte b at hb
  contradiction

theorem run (p : LocalCEvaluation.Policy) :
    let plain := original v m x schedule clock diff
    let measured := observed v m x schedule clock diff
    let f := LocalStdioEffects.initial
    LocalCEvaluation.Inserts v plain measured ∧ LocalCEvaluation.Ready p measured m f ∧
    ∃ t out es, LocalCTest.word v t 184 8 = some 1 ∧ LocalCTest.word v t 224 4 = some 1 ∧
      LocalCTest.word v t 228 4 = some 0 ∧ LocalCTest.word v t 232 8 = some 2 ∧
      LocalCEvaluation.Eval p plain m f () t f es ∧
      LocalCEvaluation.Eval p measured m f () t out es := by
  have ok : LocalCGuardLog.Lookup clock true :=
    ⟨⟨rfl, by decide, by decide, by decide⟩, by decide, rfl, rfl⟩
  have different : ∀ a b, a ≠ b → diff a b ≠ 0 := by
    intro a b h
    rw [diff,if_neg h]
    split <;> decide
  have room : Room m x 1 := by
    intro _ _ _
    rw [bucket]
    decide
  have files : LocalCEvaluation.matchesFiles LocalStdioEffects.initial LocalStdioEffects.initial :=
    fun _ _ => rfl
  obtain ⟨_,inserted,ready,j,t,out,es,first,_,state,plain,measured⟩ :=
    checked p schedule files ok (fun _ => rfl) different inputs outputs room
  unfold Result at first
  rw [bucket] at first
  have stop : j = 1 := by
    have upper : j ≤ 2 := first.bounds.2
    have positive : j ≠ 0 := by
      rintro rfl
      exact collision.1 (first.found (by decide))
    have small : ¬ 1 < j := fun lt => first.skipped 1 (by decide) lt collision.2
    omega
  subst j
  exact ⟨inserted,ready,t,out,es,state.get (.arg .atIndex) 1 rfl,state.get (.arg .hit) 1 rfl,
    state.get (.arg .grows) 0 rfl,state.get (.arg .nextCap) 2 rfl,plain,measured⟩

run_cmd do
  checkNativeProofAxioms ``selection
  checkNativeProofAxioms ``bucket
  checkNativeProofAxioms ``owner
  checkNativeProofAxioms ``inputs
  checkNativeProofAxioms ``rejected
  checkNativeProofAxioms ``outputs
  checkNativeProofAxioms ``collision
  checkNativeProofAxioms ``aliased
  checkNativeProofAxioms ``poisonNotReady
  checkNativeProofAxioms ``run

end NativeProof.LocalCLookup.Example
