import ProvenanceBalance
import ProvenanceBook
import PayloadCleanup

/-!
Predict the owner of every release from the arguments and the verified
table decisions. The prediction carries descriptors through the edits
and changes a bucket's binding only on successful growth. It consumes
neither a trace of allocation events nor any physical addresses.
-/
namespace NativeProof.ProvenancePlan
open ProvenanceOwners (Owner payloads buffer live cleanup)
open ProvenanceOrder (Op batch Ordered Sized)
open ProvenanceGrowth (grants)
open PayloadCall (Valid State)
open PayloadInput (Ready pending args)
open PayloadBalance (view)
open PayloadPredict (Chains)
open TableHistory (Supply Bounded)
open TableReplay (Input Report capture)
open HistoryTable (TableState keyOK initial)
open GrowHeap (Heap)

abbrev Storage := Fin 4 → List Owner

def storage (bs : TableArena.Blocks) : Storage := fun i => buffer (bs i)

def destroy (cs : Chains) (bs : Storage) : List Owner :=
  (DropC.indices DropC.program).flatMap fun i => payloads (PayloadFlow.fields (cs i)) ++ bs i

theorem destroy_eq (bs : TableArena.Blocks) : destroy (view bs) (storage bs) = cleanup bs :=
  (ProvenanceOwners.cleanup_eq bs).symm

def plan (supply : Supply) (n : Nat) (t : TableState) (cs : Chains) (bs : Storage) :
    List Input → List Report → Option (List Op)
  | [], [] => some ((destroy cs bs).map Op.free)
  | x :: xs, r :: rs => do
    let d := supply n x
    let step := PayloadPredict.next t cs x d
    let slot := SearchRead.bucket x.key
    let moved := grants n r
    let old := if r.error || r.requests.isEmpty then [] else bs slot
    let after := fun i => if i = slot ∧ moved ≠ [] then moved else bs i
    let tail ← plan supply (n+1) (TableReplay.decode r) step.1 after xs rs
    return batch (payloads (args x d) ++ moved) (old ++ payloads step.2.releases) ++ tail
  | _, _ => none

def schedule (supply : Supply) (n : Nat) (xs : List Input) (rs : List Report) :=
  plan supply n initial (fun _ => []) (fun _ => []) xs rs

def compute (supply : Supply) (n : Nat) (xs : List Input) :=
  (TableReplay.replay initial xs).bind (schedule supply n xs)

variable {bank : Heap} {supply : Supply} {n : Nat} {xs : List Input} {rs : List Report}
  {s : State} {t : TableState}

theorem sequence (keys : ∀ x ∈ xs, keyOK x.key)
    (before : Valid bank n s t (pending supply n xs)) (ready : Ready bank supply n xs)
    (invocations : TableC.run t xs = some rs) :
    ∃ ops, plan supply n t (view s.blocks) (storage s.blocks) xs rs = some ops ∧
      Ordered (live s.blocks) ops ∧ Sized bank ops := by
  induction xs generalizing n s t rs with
  | nil =>
    cases Option.some.inj invocations
    rw [plan, destroy_eq]
    refine ⟨_, rfl, ProvenanceOrder.finish (ProvenanceOwners.cleanup_perm _).symm, ?_⟩
    intro a hit
    simp at hit
  | cons x xs ih =>
    obtain ⟨key, data, rest⟩ := ready
    rw [pending] at before
    have valid := keys x (List.mem_cons_self ..)
    obtain ⟨r, next, l, invoked, done, predicted, _, ok, _⟩ :=
      PayloadCall.safe before valid key data
    simp only [TableC.run, invoked, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at invocations
    obtain ⟨reports, more, rfl⟩ := invocations
    obtain ⟨tail, planned, order, sizes⟩ :=
      ih (fun y hy => keys _ (List.mem_cons_of_mem _ hy)) ok rest more
    have updated := funext (ProvenanceGrowth.storage before valid key data done invoked)
    obtain ⟨once, same, extent⟩ :=
      ProvenanceBalance.transfer before valid key data done invoked predicted
    refine ⟨_, ?_, ProvenanceOrder.prepend once same order, ProvenanceOrder.sizes extent sizes⟩
    unfold storage at planned ⊢
    rw [updated] at planned
    simp only [plan, predicted, TableReplay.roundtrip, planned, Option.bind_eq_bind, Option.bind_some]
    rfl

-- No distinctness or separation premise about future physical bases.
-- Only the logical names of the supplied nonempty buffers must be fresh.
theorem from_empty (keys : ∀ x ∈ xs, keyOK x.key)
    (ready : Ready bank supply n xs) (unique : (PayloadPool.names (pending supply n xs)).Nodup)
    (h : Heap) (bound : Bounded h n) :
    ∃ ops, compute supply n xs = some ops ∧ Ordered [] ops ∧ Sized bank ops := by
  have ev : view (PayloadCleanup.start h bank).blocks = fun _ => [] := by
    funext i
    apply List.eq_nil_of_length_eq_zero
    exact PayloadEdits.count ((TableArena.initial (BucketLayout.pair (TableABI.Stored bank)) h).stored i)
  have eb : storage (PayloadCleanup.start h bank).blocks = fun _ => [] := by
    funext i
    simp [storage, buffer, GrowHeap.live, PayloadCleanup.start, TableArena.empty]
  have empty : PayloadRead.inventory (PayloadCleanup.start h bank).blocks = [] := by
    rw [PayloadBalance.inventory_eq, ev, PayloadBalance.flatten, DropC.order]
    rfl
  have before : Valid bank n (PayloadCleanup.start h bank) initial (pending supply n xs) :=
    ⟨HistoryTable.initial_sound, bound, TableArena.initial _ h,
      by rw [empty, List.nil_append]; exact ⟨unique, PayloadInput.stored ready, fun _ _ => rfl⟩⟩
  obtain ⟨last, steps, reports, _, replay, _⟩ :=
    PayloadCleanup.from_empty bank supply xs keys n h bound ready unique
  obtain ⟨ops, planned, order, sizes⟩ :=
    sequence keys before ready ((TableC.histories _ _ HistoryTable.initial_sound keys).trans replay)
  rw [ev, eb] at planned
  change Ordered (live TableArena.empty) _ at order
  rw [ProvenanceOwners.live_empty] at order
  rw [compute, replay, Option.bind_some]
  exact ⟨ops, planned, order, sizes⟩

run_cmd do
  checkNativeProofAxioms ``destroy_eq
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``from_empty

end NativeProof.ProvenancePlan
