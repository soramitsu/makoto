import LocalCDirectScan
import LocalCLookupFinish
import LocalCHashProjection

/-!
From lookup_begin to lookup_end in one execution. The memory input is
the state before the first call. All later reads, the selected slot,
iterations, break point, growth flags and capacity follow from it.
The successful capacity check needs room only for a missed insertion
into a full chain. The clock and the private stream contracts remain
caller conditions.
-/
namespace NativeProof.LocalCLookup
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Files Policy matchesFiles Eval Inserts Ready)
open LocalCGuardLog (Lookup Difference)
open LocalCLookupIO (seq)
open LocalCTransferLog (Clock)
open LocalCHash (joinInserts joinEval)
open LocalCSearch (First equal)
open LocalCBucketEnd (Arg Field labels fields segment call)

-- Keep elaboration at the field level. Unfolding an arbitrary descriptor
-- into individual bytes would normalize the whole hash and its list folds.
attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

structure Schedule where
  initial : LocalCHash.Plan
  scan : Nat → LocalCSearch.Order
  final : LocalCBucketEnd.Order
  args : List Arg
  valid : args.Perm labels
  display : List Field
  perm : display.Perm fields

def config (o : Schedule) (c : Clock) (delta : Difference) : LocalCSearch.Config :=
  ⟨c,true,delta,o.scan⟩

def original (v : Visible) (m : Memory) (x : Locals) (o : Schedule) (c : Clock) (delta : Difference) :=
  seq (LocalCHash.retained v x.hash x.storage (LocalCHash.project o.initial))
    (seq (LocalCSearch.search v (config o c delta) x.scan false)
      (segment v o.final (x.exit m) (.done ())))

def observed (v : Visible) (m : Memory) (x : Locals) (o : Schedule) (c : Clock) (delta : Difference) :=
  seq (LocalCHash.measured v c x.hash x.storage o.initial)
    (seq (LocalCSearch.search v (config o c delta) x.scan true)
      (segment v o.final (x.exit m) (call c true true x.storage.owners x.loc o.args o.display)))

def Result (m : Memory) (x : Locals) (j : Nat) :=
  First m x.scan (x.info m).ptr (x.info m).len 0 j

def Room (m : Memory) (x : Locals) (insert : Nat) :=
  insert ≠ 0 → (∀ j, j < (x.info m).len → ¬ equal m x.scan (x.info m).ptr j) →
    (x.info m).len = (x.info m).cap → (x.info m).cap ≤ 4

variable {v : Visible} {m u : Memory} {x : Locals} {j insert : Nat}
  {c : Clock} {delta : Difference} {f g : Files}

theorem resultOfSearch (env : Entry v m x) (done : Done v m u x)
    (first : First u x.scan (x.info m).ptr (x.info m).len 0 j) : Result m x j := by
  have same (l : Nat) (hl : l < (x.info m).len) :
      equal u x.scan (x.info m).ptr l ↔ equal m x.scan (x.info m).ptr l := by
    unfold equal
    have query : LocalCDecision.data u x.scan.q = LocalCDecision.data m x.scan.q :=
      (env.key.after done).2
    rw [((env.row l hl).after done).2, query]
  exact ⟨first.bounds, fun l lo hi =>
    fun matched => first.skipped l lo hi ((same l (Nat.lt_of_lt_of_le hi first.bounds.2)).mpr matched),
    fun lt => (same _ lt).mp (first.found lt)⟩

theorem space (room : Room m x insert) (first : Result m x j)
    (grow : (x.result m insert j).grows = true) : (x.result m insert j).cap ≤ 4 := by
  simp [Locals.result, LocalCBucketEnd.Data.grows, LocalCBucketEnd.Data.hit] at grow
  obtain ⟨⟨nonzero, miss⟩, full⟩ := grow
  exact room nonzero (fun l lt => first.skipped l (Nat.zero_le l) (by omega)) full

-- The observed call and the original run start with matching public
-- files. There is no requirement that their private files match.
theorem checked (p : Policy) (o : Schedule) (io : matchesFiles f g) (ok : Lookup c true)
    (fresh : c.row = 1 → g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (env : Entry v m x) (post : Tail v m x insert) (room : Room m x insert) :
    let plain := original v m x o c delta
    let measured := observed v m x o c delta
    LocalCSearchText.Source ∧ Inserts v plain measured ∧ Ready p measured m g ∧
    ∃ j t out es, Result m x j ∧ matchesFiles f out ∧
      LocalCBucketEnd.State v t (x.exit m) (LocalCBucketEnd.finish (x.exit m) (x.result m insert j)) ∧
      Eval p plain m f () t f es ∧ Eval p measured m g () t out es := by
  obtain ⟨add1,_,u,_,raw1,ran1,_,done⟩ :=
    LocalCHash.prefix (s := x.hash) (l := x.storage) (m := m) (v := v) p g o.initial ok fresh env.query env.table f
  rw [LocalCHash.programProjection] at add1 raw1
  have good : LocalCSearch.Good (config o c delta) := ⟨ok,different⟩
  obtain ⟨source,add2,_,j,t,h,_,first,stop,files,raw2,ran2⟩ :=
    LocalCSearch.checkedSearch p (publicFiles p m c x io) good (env.start (u := u) done)
  have result := resultOfSearch env done first
  obtain ⟨state,add3,_,same,raw3,ran3⟩ := LocalCBucketEnd.finishedPair
    (s := x.exit m) (d := x.result m insert j) (base := x.storage.owners)
    (order := o.args) (display := o.display) p f h files o.final
    (post.after env done stop) post.bound (space room result) env.table.place.array
    (LocalCHash.selected m x.hash).isLt rfl ok o.valid o.perm
  have added := joinInserts add1 (joinInserts add2 add3)
  have plain := joinEval raw1 (joinEval raw2 raw3)
  have measured := joinEval ran1 (joinEval ran2 ran3)
  exact ⟨source, added, LocalCEvaluation.necessary added measured,
    j,LocalCBucketEnd.last t (x.exit m) (x.result m insert j),_,_,result,same,state,plain,measured⟩

run_cmd do
  checkNativeProofAxioms ``resultOfSearch
  checkNativeProofAxioms ``space
  checkNativeProofAxioms ``checked

end NativeProof.LocalCLookup
