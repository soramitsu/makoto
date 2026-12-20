import LocalCHashProjection
import LocalCPrepare
import LocalCLookupEntry

/-!
The hash and bucket prefix writes two scalar locals, the owner pointer,
and the before descriptor. Derive availability of all four destinations
from the stores themselves, including the index that goes out of scope.
-/
namespace NativeProof.LocalCExit
open LocalCFrame (Byte Memory Visible inside install plan)
open LocalCPrepare (Mapped)
open LocalCMove (Writable)
open LocalCHash (wordWritable)
open LocalCLookup (Locals Entry Done)
open LocalCEvaluation (Eval Files Policy)
open LocalCGuardLog (Lookup)
open LocalCTransferLog (Clock)

variable {v : Visible} {m u : Memory} {a b n k : Nat} {x : Locals}

theorem stored (m : Memory) (a : Nat) (bs : List Byte) :
    Mapped m (install m (.store a bs) (plan (.store a bs) [])) := by
  intro i live
  simp only [install,plan,LocalCFrame.target,List.getElem?_map]
  split
  · cases bs[i-a]? <;> nofun
  · exact live

theorem both (left : Writable u a n) (right : Writable u b k)
    (same : ∀ i, ¬inside ⟨a,n⟩ i → ¬inside ⟨b,k⟩ i → u i = m i) : Mapped m u := by
  intro i h
  by_cases ha : inside ⟨a,n⟩ i
  · change a ≤ i ∧ i < a+n at ha
    simpa only [Nat.add_sub_of_le ha.1] using left (i-a) (by omega)
  by_cases hb : inside ⟨b,k⟩ i
  · change b ≤ i ∧ i < b+k at hb
    simpa only [Nat.add_sub_of_le hb.1] using right (i-b) (by omega)
  rw [same i ha hb]
  exact h

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected

theorem hash (p : Policy) (f : Files) (o : LocalCHash.Plan) {c : Clock}
    (ok : Lookup c true) (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (env : Entry v m x) :
    ∃ u es, Eval p (LocalCHash.plain v c x.hash x.storage o) m f () u f es ∧
      Done v m u x ∧ Mapped m u := by
  obtain ⟨_,_,u,_,raw,_,_,stable,index,slot⟩ :=
    LocalCHash.queryLoop p f o.hash o.query ok fresh env.query
  have table := env.table
  have idx := (LocalCHash.selected m x.hash).isLt
  obtain ⟨t,_,init,_,saved,slot',current⟩ :=
    LocalCHash.ownerEval p table.place stable slot idx
  have live := (LocalCHash.across stable saved table.entryFree).readable table.readable
  have space := (LocalCHash.across stable saved table.localFree).writable table.writable
  have eq := LocalCHash.matching table stable saved current
  obtain ⟨_,_,before,_⟩ :=
    LocalCBucket.checkedBefore p f ok o.perm table.table idx slot'
      table.publicEntry live table.publicLocal space o.checks eq
  have initMap := both (wordWritable index) (wordWritable slot) stable
  have currentMap := Mapped.ofRange (wordWritable current) saved
  have copyMap := stored t x.storage.before
    (LocalCGuardLog.effect t (LocalCBucket.entry x.storage.table (x.slot m)) 24).reads
  exact ⟨_,_,LocalCHash.joinEval raw (LocalCHash.joinEval (init f) before),
    LocalCHash.initialized table stable saved slot' current,
    initMap.trans (currentMap.trans copyMap)⟩

run_cmd do
  checkNativeProofAxioms ``stored
  checkNativeProofAxioms ``both
  checkNativeProofAxioms ``hash

end NativeProof.LocalCExit
