import LocalCScanState
import LocalCHashBucket
import LocalCCandidateOutput
import LocalCBucketSlots

/-!
One set of initial C objects for the hash, owner and candidate search.
The selected bucket, all its fields and the owner pointer are functions
of memory. No intermediate state, hash trace or candidate list is given.
-/
namespace NativeProof.LocalCLookup
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Files Policy matchesFiles)
open LocalCMove (Public Writable)
open LocalCCandidate (metadata entry)
open LocalCHash (Same Apart Final)
open LocalCSearch (Vector Outside Start)
open LocalCDecision (data)
open LocalCTransferLog (Clock)
open LocalCAggregate (Separate)

structure Locals where
  hash : LocalCHash.Slots
  storage : LocalCHash.Storage
  index : Nat
  k : Nat
  insert : Nat
  hit : Nat
  grows : Nat
  next : Nat

def Locals.scan (x : Locals) : LocalCSearch.Slots :=
  ⟨x.storage.before, x.index, x.k, x.hash.key, x.storage.current⟩

def Locals.slot (x : Locals) (m : Memory) := (LocalCHash.selected m x.hash).val
def Locals.ptr (x : Locals) (m : Memory) := LocalCBucketEnd.owner x.storage.owners (x.slot m)
def Locals.info (x : Locals) (m : Memory) := metadata m (LocalCBucket.entry x.storage.table (x.slot m))

def Locals.loc (x : Locals) : LocalCBucketEnd.Arg → Nat
  | .slot => x.hash.slot
  | .owner => x.storage.current
  | .atIndex => x.index
  | .hit => x.hit
  | .grows => x.grows
  | .nextCap => x.next

def Locals.exit (x : Locals) (m : Memory) : LocalCBucketEnd.Slots :=
  ⟨x.loc, x.insert, x.ptr m⟩

def Free (x : Locals) (a n : Nat) :=
  Apart x.hash x.storage a n ∧ Separate x.storage.before a n

structure Key (v : Visible) (m : Memory) (x : Locals) (a : Nat) : Prop where
  vector : Vector v m x.scan a
  head : Free x a 24
  bytes : Free x (metadata m a).ptr (metadata m a).len

structure Entry (v : Visible) (m : Memory) (x : Locals) : Prop where
  query : LocalCHash.Entry v m x.hash
  table : LocalCHash.Tables v m x.hash x.storage (x.slot m)
  key : Key v m x x.hash.key
  row : ∀ j, j < (x.info m).len → Key v m x (entry (x.info m).ptr j)
  limit : (x.info m).len ≤ 8
  ownerRange : Outside x.scan x.storage.current 8
  lengthRange : Outside x.scan (x.ptr m+8) 8
  beforeRange : Outside x.scan x.storage.before 8
  independent : Separate x.k x.index 8
  localIndex : Public v x.index 8
  localKey : Public v x.k 24
  indexSpace : Writable m x.index 8
  keySpace : Writable m x.k 24
  indexFree : Free x x.index 8
  keyFree : Free x x.k 24
  aligned : x.k % 8 = 0
  address : x.k ≠ 0 ∧ x.k+24 < 2^64
  indexAddress : x.index ≠ 0 ∧ x.index % 8 = 0 ∧ x.index+8 < 2^64

variable {m u : Memory} {v : Visible} {x : Locals} {a n : Nat}

def Done (v : Visible) (m u : Memory) (x : Locals) :=
  Final v m u x.hash x.storage (x.slot m)

theorem Done.same (done : Done v m u x) (free : Free x a n) : Same m u a n :=
  done.frame a n free.1 free.2

theorem Key.after (key : Key v m x a) (done : Done v m u x) :
    Vector v u x.scan a ∧ data u a = data m a := by
  have vec := key.vector
  have head := done.same key.head
  have pay := done.same key.bytes
  have eq : metadata u a = metadata m a := by
    unfold metadata
    rw [show LocalCImages.scalar u a 8 = LocalCImages.scalar m a 8 from head.field 0 (by decide),
      head.field 8 (by decide), head.field 16 (by decide)]
  refine ⟨⟨⟨vec.head.nonnull, vec.head.aligned, vec.head.bound,
    head.readable vec.head.live, by rw [eq]; exact vec.head.checked⟩, vec.pub,
    ⟨by rw [eq]; exact vec.pay.bound, by rw [eq]; exact pay.readable vec.pay.live⟩,
    by rw [eq]; exact vec.exposed, vec.fields, by rw [eq]; exact vec.payload⟩, ?_⟩
  rw [data, eq, pay.image, data]

theorem Entry.start (env : Entry v m x) (done : Done v m u x) :
    Start v u x.scan (x.info m).ptr (x.ptr m) (x.info m).len := by
  have length := done.frame _ _ env.table.lengthFree env.table.dstLength
  exact ⟨done.current, (length.wordAt v).trans env.table.length, done.ptr, env.limit,
    env.ownerRange, env.lengthRange, env.beforeRange, (env.key.after done).1,
    fun j hj => ((env.row j hj).after done).1, env.independent, env.localIndex, env.localKey,
    (done.same env.indexFree).writable env.indexSpace, (done.same env.keyFree).writable env.keySpace,
    env.aligned, env.address, env.indexAddress⟩

theorem journalOther (p : Policy) (c : Clock) (data i : Nat) (xs : List LocalLookup.HashStep)
    (g : Files) (j : Nat) (hj : j < 4) : LocalCHash.journal p c data i xs g j = g j := by
  have t : j ≠ 4 := by omega
  have l : j ≠ 5 := by omega
  induction xs generalizing i g with
  | nil => rfl
  | cons step xs ih =>
    obtain ⟨b,h⟩ := step
    rw [LocalCHash.journal, ih]
    simp [LocalCHash.emitted, LocalCGuardLog.marked, LocalCGuardLog.send, LocalCImages.textOut,
      LocalCHex.emit, LocalCEvaluation.put, t, l]

theorem publicFiles (p : Policy) (m : Memory) (c : Clock) (x : Locals) {f g : Files}
    (io : matchesFiles f g) :
    matchesFiles f (LocalCHash.files p m g c x.hash x.storage) := by
  intro j hj
  have t : j ≠ 4 := by omega
  have l : j ≠ 5 := by omega
  rw [io j hj, LocalCHash.files, LocalCBucket.output]
  simp only [LocalCGuardLog.marked, LocalCGuardLog.send, LocalCImages.textOut, LocalCHex.emit,
    LocalCEvaluation.put, if_neg t, if_neg l, LocalCHash.output]
  rw [journalOther _ _ _ _ _ _ _ hj, (LocalCCandidate.unchanged (index := 0) l t).2]

run_cmd do
  checkNativeProofAxioms ``Done.same
  checkNativeProofAxioms ``Key.after
  checkNativeProofAxioms ``Entry.start
  checkNativeProofAxioms ``journalOther
  checkNativeProofAxioms ``publicFiles

end NativeProof.LocalCLookup
