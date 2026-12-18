import LocalCHashOwners
import LocalCBucketCheck

/-!
Direct lookup prefix through the length and capacity CHECK. No slot or
owner value is supplied by a trace. Only the selected bucket and its
corresponding owner metadata are required readable in the initial memory.
Every access to either local is justified from a preceding C assignment.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Effect inside)
open LocalCEvaluation (Tree Eval Inserts Policy Files Event Ready necessary chain sequence)
open LocalCImages (Code scalar)
open LocalCMove (Public Readable Writable)
open LocalCTest (word)
open LocalCGuardLog (Lookup)
open LocalCTransferLog (Clock)
open LocalCLookupIO (seq appendEval)
open LocalCCandidate (Order metadata)
open LocalCBucketEnd (owner)
open LocalCBucket (entry Table Member members Checks check Matches checkedBefore)
open LocalCAggregate (saved store preservedWord)

structure Plan where
  query : Order
  hash : Schedule
  fields : List Member
  perm : fields.Perm members
  checks : Checks

structure Tables (v : Visible) (m : Memory) (s : Slots) (l : Storage) (i : Nat) : Prop where
  place : Place v m s l
  table : Table l.table
  publicEntry : Public v (entry l.table i) 24
  readable : Readable m (entry l.table i) 24
  entryFree : Apart s l (entry l.table i) 24
  length : word v m (owner l.owners i+8) 8 = some (scalar m (entry l.table i+8) 8)
  cap : word v m (owner l.owners i+16) 8 = some (scalar m (entry l.table i+16) 8)
  lengthFree : Apart s l (owner l.owners i+8) 8
  capFree : Apart s l (owner l.owners i+16) 8
  dstAddress : l.before ≠ 0 ∧ l.before % 8 = 0 ∧ l.before+24 < 2^64
  publicLocal : Public v l.before 24
  writable : Writable m l.before 24
  localFree : Apart s l l.before 24
  dstLength : LocalCAggregate.Separate l.before (owner l.owners i+8) 8
  dstCap : LocalCAggregate.Separate l.before (owner l.owners i+16) 8

structure Final (v : Visible) (m u : Memory) (s : Slots) (l : Storage) (i : Nat) : Prop where
  slot : word v u s.slot 8 = some i
  current : word v u l.current 8 = some (owner l.owners i)
  ptr : word v u l.before 8 = some (scalar m (entry l.table i) 8)
  length : word v u (l.before+8) 8 = some (scalar m (entry l.table i+8) 8)
  cap : word v u (l.before+16) 8 = some (scalar m (entry l.table i+16) 8)
  frame : ∀ a n, Apart s l a n → LocalCAggregate.Separate l.before a n → Same m u a n

def complete (v : Visible) (l : Storage) (o : Plan) (r : Tree Effect) : Code :=
  chain (fun _ => check v o.checks l.before l.current) (chain (store l.before) r)

def plain (v : Visible) (c : Clock) (s : Slots) (l : Storage) (o : Plan) :=
  seq (original v c s o.hash) (seq (ownerInit v s l)
    (complete v l o (LocalCBucket.original v l.table s.slot)))

def measured (v : Visible) (c : Clock) (s : Slots) (l : Storage) (o : Plan) :=
  seq (observed v c s o.hash o.query) (seq (ownerInit v s l)
    (complete v l o (LocalCBucket.observed v l.table s.slot c true o.fields)))

def files (p : Policy) (m : Memory) (f : Files) (c : Clock) (s : Slots) (l : Storage) :=
  LocalCBucket.output p m (output p m f c s) c (entry l.table (selected m s).val)

variable {v : Visible} {m u t : Memory} {s : Slots} {l : Storage} {c : Clock} {i a : Nat}

theorem bucketImage (p : Policy) (f : Files) (c : Clock) (same : Same m t a 24) :
    LocalCBucket.output p t f c a = LocalCBucket.output p m f c a := by
  have eq : LocalCBucket.image t (LocalCBucket.header a) =
      LocalCBucket.image m (LocalCBucket.header a) := by
    funext j
    cases j
    · exact same.field 0 (by decide)
    · exact same.field 8 (by decide)
    · exact same.field 16 (by decide)
  rw [LocalCBucket.output, LocalCBucket.output, eq]

theorem matching (table : Tables v m s l i) (stable : Stable s m u)
    (store : unchanged l.current u t)
    (current : word v t l.current 8 = some (owner l.owners i)) :
    Matches v t (entry l.table i) l.before l.current (owner l.owners i) := by
  have data := across stable store table.entryFree
  have localFree := table.localFree.2
  refine ⟨current,?_,?_,?_,table.dstLength,table.dstCap⟩
  · rw [(across stable store table.lengthFree).wordAt v, data.field 8 (by decide)]
    exact table.length
  · rw [(across stable store table.capFree).wordAt v, data.field 16 (by decide)]
    exact table.cap
  · unfold LocalCAggregate.Separate
    unfold Separate at localFree
    omega

theorem initialized (table : Tables v m s l i) (stable : Stable s m u)
    (store : unchanged l.current u t) (slot : word v t s.slot 8 = some i)
    (current : word v t l.current 8 = some (owner l.owners i)) :
    Final v m (saved t (entry l.table i) l.before) s l i := by
  have data := across stable store table.entryFree
  have live := data.readable table.readable
  have free : LocalCAggregate.Separate l.before s.slot 8 := by
    have apart := table.localFree.1.2
    unfold Separate at apart
    unfold LocalCAggregate.Separate
    omega
  have matchFields := matching table stable store current
  obtain ⟨ptr,len,cap⟩ := LocalCBucket.beforeWords table.publicLocal live
  rw [data.field 8 (by decide)] at len
  rw [data.field 16 (by decide)] at cap
  have first : scalar t (entry l.table i) 8 = scalar m (entry l.table i) 8 :=
    data.field 0 (by decide)
  rw [first] at ptr
  refine ⟨(preservedWord free _ _ _).trans slot,
    (preservedWord matchFields.slotFree _ _ _).trans current,ptr,len,cap,?_⟩
  intro addr n out dst j bound
  have disjoint : ¬inside ⟨l.before,24⟩ (addr+j) := by
    unfold LocalCAggregate.Separate at dst
    simp only [inside]
    omega
  rw [LocalCAggregate.outside disjoint]
  exact across stable store out j bound

theorem comparisonCount (o : Checks) (before current ptr : Nat) :
    (LocalCBucket.comparisons o before current ptr).length = 6 := by
  unfold LocalCBucket.comparisons LocalCBucket.addresses LocalCMoveArgs.pair
  split <;> split <;> rfl

theorem joinInserts {a b r w : Code} (left : Inserts v a b) (right : Inserts v r w) :
    Inserts v (seq a r) (seq b w) :=
  sequence (k := fun _ => r) (l := fun _ => w) left (fun _ => right)

theorem joinEval {p : Policy} {f g h : Files} {a b : Code} {xs ys : List Event}
    (left : Eval p a m f () u g xs) (right : Eval p b u g () t h ys) :
    Eval p (seq a b) m f () t h (xs ++ ys) :=
  appendEval (k := fun _ => b) left right

theorem «prefix» (p : Policy) (f : Files) (o : Plan)
    (ok : Lookup c true) (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (env : Entry v m s) (table : Tables v m s l (selected m s).val) (originalFiles : Files := f) :
    Inserts v (plain v c s l o) (measured v c s l o) ∧ Ready p (measured v c s l o) m f ∧
    ∃ u es, Eval p (plain v c s l o) m originalFiles () u originalFiles es ∧
      Eval p (measured v c s l o) m f () u (files p m f c s l) es ∧
      es.length = 15 + 8 * (metadata m s.key).len ∧ Final v m u s l (selected m s).val := by
  obtain ⟨h1,_,u,xs,raw,obs,nx,stable,_,slot⟩ := queryLoop p f o.hash o.query ok fresh env originalFiles
  obtain ⟨t,ys,init,ny,stored,slot',current⟩ :=
    ownerEval p table.place stable slot (selected m s).isLt
  have same := across stable stored table.entryFree
  have live := same.readable table.readable
  have space := (across stable stored table.localFree).writable table.writable
  have eq := matching table stable stored current
  have bucketRun (g : Files) := checkedBefore p g ok o.perm table.table (selected m s).isLt
    slot' table.publicEntry live table.publicLocal space o.checks eq
  obtain ⟨h3,_,plainRun,_⟩ := bucketRun originalFiles
  obtain ⟨_,_,_,measuredRun⟩ := bucketRun (output p m f c s)
  rw [bucketImage p _ c same] at measuredRun
  have keep := joinInserts h1 (joinInserts (ownerInserts (v := v) (s := s) (l := l)) h3)
  have run := joinEval obs (joinEval (init _) measuredRun)
  refine ⟨keep,necessary keep run,_,_,joinEval raw (joinEval (init originalFiles) plainRun),run,
    ?_,initialized table stable stored slot' current⟩
  simp only [List.length_append, nx, ny, List.length_cons, List.length_nil,
    LocalCMoveArgs.loads, List.length_map, comparisonCount]
  omega

run_cmd do
  checkNativeProofAxioms ``bucketImage
  checkNativeProofAxioms ``matching
  checkNativeProofAxioms ``initialized
  checkNativeProofAxioms ``comparisonCount
  checkNativeProofAxioms ``joinInserts
  checkNativeProofAxioms ``joinEval
  checkNativeProofAxioms ``«prefix»

end NativeProof.LocalCHash
