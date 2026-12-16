import PayloadReturn

/-!
A verified call consumes the supplied owners and the live entries
of the selected bucket. It executes the callee and caller drops on
one payload heap, including the read between them. Future arguments
and unrelated payloads are preserved by the two release phases.
-/
namespace NativeProof.PayloadCall
open PayloadC (Raw)
open PayloadRead (inventory)
open PayloadFlow (Log)
open PayloadBalance (view)
open PayloadPool (Owns drain)
open PayloadInput (args)
open GrowHeap (Heap)
open TableArena (Blocks Covers)
open TableABI (Stored Supplied)
open TableHeap (Data)
open TableReplay (Input capture)
open TableHistory (Bounded Preserved answer)
open HistoryTable (TableState TableRun Sound keyOK)
open GetAllocation (Bytes)

structure State where
  buckets : Heap
  blocks : Blocks
  pool : Heap

def call (s : State) (x : Input) (d : Data) (n : Nat) : Option (State × Log × Option Bytes) := do
  let (h, bs, log) ← PayloadStep.execute s.buckets s.blocks s.pool x d n
  let mid ← drain s.pool log.inside
  let (after, old) ← PayloadReturn.receive mid x d log
  return (⟨h, bs, after⟩, log, old)

structure Valid (bank : Heap) (n : Nat) (s : State) (t : TableState) (more : List Raw) : Prop where
  sound : Sound t
  bound : Bounded s.buckets n
  covers : Covers (BucketLayout.pair (Stored bank)) s.buckets s.blocks t
  owns : Owns bank s.pool (inventory s.blocks ++ more)

variable {bank : Heap} {s : State} {t : TableState} {x : Input} {d : Data} {n : Nat} {later : List Raw}

private theorem encoded (ok : Supplied bank x d) :
    TableHeap.Encodes (Stored bank) x.key x.value d := by
  unfold Supplied at ok
  cases hv : x.value with
  | none => trivial
  | some v =>
    rw [hv] at ok
    exact ⟨ok.1, (TableABI.decodes ok.1).2, ok.2, (TableABI.decodes ok.2).2⟩

private theorem advance (before : Valid bank n s t (args x d ++ later))
    (valid : keyOK x.key) (data : Supplied bank x d) :
    ∃ r h bs,
      TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r ∧
      TableHeap.step s.buckets s.blocks t x.key x.value d (answer n x) = some (h, bs) ∧
      Sound r.state ∧ Covers (BucketLayout.pair (Stored bank)) h bs r.state ∧
      Bounded h (n + 1) ∧ Preserved s.buckets s.blocks h bs := by
  obtain ⟨h, bs, out, reports, ran, _, good, stored, bound, kept⟩ :=
    TableHistory.sequence (Stored bank) (fun _ _ => d) [x] (by simpa) (by
      simpa using encoded data) n s.buckets s.blocks t before.bound before.sound before.covers
  simp only [TableHistory.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ran
  obtain ⟨r, invoked, ⟨bh, blocks⟩, wrote, ⟨_, _, _, _⟩, eq, result⟩ := ran
  simp only [Prod.mk.injEq] at eq result
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result
  have denied : (answer n x).isNone = decide (x.failAt = 1) := by
    by_cases e : x.failAt = 1 <;> simp [answer, e]
  rw [denied] at invoked
  exact ⟨r, _, _, invoked, wrote, good, stored, bound, kept⟩

theorem safe (before : Valid bank n s t (args x d ++ later)) (valid : keyOK x.key)
    (key : Stored bank x.key d.key) (data : Supplied bank x d) :
    ∃ r next l,
      TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r ∧
      call s x d n = some (next, l, (capture r).previous) ∧
      PayloadPredict.next t (view s.blocks) x d = (view next.blocks, l) ∧
      l.error = (capture r).error ∧ Valid bank (n+1) next r.state later ∧
      Preserved s.buckets s.blocks next.buckets next.blocks ∧
      drain s.pool l.releases = some next.pool ∧
      (inventory s.blocks ++ (args x d ++ later)).Perm
        (l.releases ++ (inventory next.blocks ++ later)) := by
  obtain ⟨r, bh, bs, invoked, wrote, good, stored, bound, kept⟩ := advance before valid data
  have fresh : ∀ q, answer n x = some q → s.buckets q = none := by
    intro q eq
    unfold answer at eq
    split at eq
    · contradiction
    · cases Option.some.inj eq
      exact before.bound _ (Nat.le_refl _)
  obtain ⟨l, ran, trace⟩ := PayloadStep.same before.sound valid before.covers before.owns
    key data fresh wrote
  obtain ⟨mid, after, inside, active, released, owned⟩ :=
    PayloadBalance.transfer before.covers trace before.owns
  obtain ⟨err, returned⟩ := PayloadReturn.handoff before.sound valid before.covers invoked key
    (congrArg Prod.snd trace) active released
  refine ⟨r, ⟨bh, bs, after⟩, l, invoked, ?_, trace, err, ⟨good, bound, stored, owned⟩, kept, ?_, ?_⟩
  · simp only [call, ran, Option.bind_eq_bind, Option.bind_some, inside, returned]
    rfl
  · rw [Log.releases, PayloadPool.drain_append, inside, Option.bind_some]
    exact released
  · rw [← List.append_assoc, ← List.append_assoc]
    exact (List.perm_append_comm.trans (PayloadBalance.partition before.covers trace)).append_right _

run_cmd checkNativeProofAxioms ``safe

end NativeProof.PayloadCall
