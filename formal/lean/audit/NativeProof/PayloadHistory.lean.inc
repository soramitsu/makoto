import PayloadCall

/-!
Run an arbitrary sequence on byte heaps. Each call reads the current
payload heap. The immutable bank, logical table and reports occur
only on the proof side. Each step's log is linked to its new bytes.
-/
namespace NativeProof.PayloadHistory
open PayloadRead (inventory)
open PayloadPool (drain)
open PayloadFlow (Log)
open PayloadPredict (Chains)
open PayloadBalance (view)
open PayloadInput (pending Ready)
open PayloadCall (State Valid)
open TableReplay (Input Report capture)
open TableHistory (Supply Preserved Protects)
open HistoryTable (TableState keyOK)
open GrowHeap (Heap)
open GetAllocation (Bytes)

abbrev Steps := List (Chains × Log)
abbrev Replies := List (Bool × Option Bytes)

def replies (rs : List Report) : Replies := rs.map (fun r => (r.error, r.previous))

def releases (steps : Steps) := steps.flatMap (fun s => s.2.releases)

def run (supply : Supply) (n : Nat) (s : State) :
    List Input → Option (State × Steps × Replies)
  | [] => some (s, [], [])
  | x :: xs => do
    let (next, log, old) ← PayloadCall.call s x (supply n x) n
    let (last, steps, output) ← run supply (n+1) next xs
    return (last, (view next.blocks, log) :: steps, (log.error, old) :: output)

private theorem trans {a b c : State}
    (first : Protects a.buckets a.blocks b.buckets b.blocks)
    (second : Protects b.buckets b.blocks c.buckets c.blocks) :
    Protects a.buckets a.blocks c.buckets c.blocks := by
  intro p outside
  obtain ⟨old, mid⟩ := first p outside
  obtain ⟨now, last⟩ := second p mid
  exact ⟨now.trans old, last⟩

theorem sequence (bank : Heap) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key) (n : Nat) (s : State) (t : TableState)
    (before : Valid bank n s t (pending supply n xs)) (ready : Ready bank supply n xs) :
    ∃ last steps out reports,
      run supply n s xs = some (last, steps, replies reports) ∧
      TableC.run t xs = some reports ∧
      PayloadPredict.run supply n t (view s.blocks) xs reports = some steps ∧
      Valid bank (n + xs.length) last out [] ∧
      Preserved s.buckets s.blocks last.buckets last.blocks ∧
      drain s.pool (releases steps) = some last.pool ∧
      (inventory s.blocks ++ pending supply n xs).Perm
        (releases steps ++ inventory last.blocks) := by
  induction xs generalizing n s t with
  | nil =>
    exact ⟨s, [], t, [], rfl, rfl, rfl, before,
      ⟨fun _ hp => ⟨rfl, hp⟩, fun _ hp => ⟨rfl, hp⟩⟩, rfl, by simp [pending, releases]⟩
  | cons x xs ih =>
    obtain ⟨key, data, tail⟩ := ready
    rw [pending] at before
    obtain ⟨r, next, l, invoked, done, predicted, error, valid, kept, released, owners⟩ :=
      PayloadCall.safe before (keys _ (List.mem_cons_self ..)) key data
    obtain ⟨last, steps, out, reports, ran, observed, replay, good, stable, freed, rest⟩ :=
      ih (fun y hy => keys _ (List.mem_cons_of_mem _ hy)) (n+1) next r.state valid tail
    refine ⟨last, (view next.blocks, l) :: steps, out, capture r :: reports,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [run, done, Option.bind_eq_bind, Option.bind_some, ran, error, replies, List.map_cons]
      rfl
    · simp [TableC.run, invoked, observed]
    · simp [PayloadPredict.run, predicted, TableReplay.roundtrip, replay]
    · rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
      exact good
    · exact ⟨trans (a := s) (b := next) (c := last) kept.1 stable.1,
        trans (a := last) (b := next) (c := s) stable.2 kept.2⟩
    · change drain s.pool (l.releases ++ releases steps) = some last.pool
      rw [PayloadPool.drain_append, released, Option.bind_some, freed]
    · change (inventory s.blocks ++ (PayloadInput.args x (supply n x) ++ pending supply (n+1) xs)).Perm
        ((l.releases ++ releases steps) ++ inventory last.blocks)
      rw [List.append_assoc l.releases]
      exact owners.trans (rest.append_left _)

run_cmd checkNativeProofAxioms ``sequence

end NativeProof.PayloadHistory
