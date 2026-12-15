import PlainPool
import PlainPreserve
import PayloadObserved

/-!
Replay successive calls on the untagged heap. Every argument must have
a live allocation at its own call. Between calls the arena may reuse
addresses, but must keep the owners retained by the table. The next
call executes with the preceding physical buckets and payloads.
-/
namespace NativeProof.PlainHistory
open PayloadInput (pending args Ready)
open PayloadPool (names Owns)
open PayloadRead (inventory)
open PayloadCall (Valid State)
open PayloadHistory (Steps Replies)
open PayloadBalance (view)
open PayloadC (Raw)
open HistoryTable (keyOK TableState initial)
open TableReplay (Input)
open TableHistory (Supply Bounded)
open PlainLayout (Resident base)
open PlainPreserve (Keeps)
open PlainEdit (translate chains log)
open PlainPool (Exact)
open GrowHeap (Heap)

abbrev Timeline := Nat → Arena.State

def Schedule (bank : Heap) (supply : Supply) (slots : Timeline) (n : Nat) :
    List Input → List (List Nat) → Prop
  | [], [] => True
  | x :: xs, survivors :: rest =>
    (∀ p ∈ names (args x (supply n x)), Resident (slots n) bank p) ∧
    (∃ es, Arena.run (slots n) es = some (slots (n+1)) ∧ ∀ p ∈ survivors, Keeps es p) ∧
    Schedule bank supply slots (n+1) xs rest
  | _, _ => False

def run (bank : Heap) (supply : Supply) (slots : Timeline) (n : Nat) (s : State) :
    List Input → Option (State × Steps × Replies)
  | [] => some (s, [], [])
  | x :: xs => do
    let d := supply n x
    let pool ← PlainPool.add (slots n) bank s.pool (args x d)
    let arg := PlainEdit.arguments (base (slots n)) d
    let (after, emitted, old) ← PayloadCall.call ⟨s.buckets, s.blocks, pool⟩ x arg n
    let (last, tail, output) ← run bank supply slots (n+1) after xs
    return (last, (view after.blocks, emitted) :: tail, (emitted.error, old) :: output)

def moved (slots : Timeline) (n : Nat) : Steps → Steps
  | [] => []
  | (cs, l) :: steps =>
    (chains (base (slots n)) cs, log (base (slots n)) l) :: moved slots (n+1) steps

variable {bank backing : Heap} {supply : Supply} {slots : Timeline} {n : Nat}
  {xs : List Input} {ds : List Raw} {s t : Arena.State} {es : List Arena.Event}

theorem preserved (ok : Arena.Good s) (ran : Arena.run s es = some t)
    (here : ∀ p ∈ names ds, Resident s bank p) (keep : ∀ p ∈ names ds, Keeps es p)
    (stored : ∀ d ∈ ds, ∃ v, TableABI.Stored bank v d)
    (current : Exact s bank backing ds) : Exact t bank backing ds := by
  intro addr
  have eq : PlainPool.addresses s ds = PlainPool.addresses t ds :=
    congrArg names (PlainPreserve.inventory ok ran here keep)
  rw [current, ← eq]
  split
  · rename_i hit
    obtain ⟨raw, mem, owner⟩ := List.mem_filterMap.mp hit
    obtain ⟨d, present, rfl⟩ := List.mem_map.mp mem
    obtain ⟨v, good⟩ := stored _ present
    have src (p : Nat) (h : PayloadC.owner d = some p) : p ∈ names ds :=
      List.mem_filterMap.mpr ⟨_, present, h⟩
    rw [(PlainLayout.translated ok good (fun p h => here p (src p h))).2] at owner
    obtain ⟨p, id, rfl⟩ := Option.map_eq_some_iff.mp owner
    exact (PlainPreserve.resident ok ran (here _ (src p id)) (keep _ (src p id))).2.2
  · rfl

structure Aligned (bank : Heap) (slots : Timeline) (n : Nat) (src dst : State)
    (table : TableState) : Prop where
  good : Arena.Good (slots n)
  shape : PlainMove.Shape dst.buckets dst.blocks table
  bound : Bounded dst.buckets n
  layout : view dst.blocks = chains (base (slots n)) (view src.blocks)
  active : ∀ p ∈ names (inventory src.blocks), Resident (slots n) bank p
  exact : Exact (slots n) bank dst.pool (inventory src.blocks)

variable {src dst last : State} {table : TableState} {steps : Steps} {output : Replies}

private theorem head {x : Input} {d : TableHeap.Data} {later : List Raw}
    (before : Valid bank n src table (args x d ++ later))
    (link : Aligned bank slots n src dst table)
    (incoming : ∀ p ∈ names (args x d), Resident (slots n) bank p) :
    Owns bank src.pool (inventory src.blocks ++ args x d) ∧
    ∀ p ∈ names (inventory src.blocks ++ args x d), Resident (slots n) bank p := by
  have all := before.owns
  rw [← List.append_assoc] at all
  have active := all.active
  have once := all.distinct
  rw [names, List.filterMap_append] at once active
  refine ⟨⟨(List.nodup_append.mp once).1, fun _ h => all.stored _ (List.mem_append_left _ h),
    fun _ h => active _ (List.mem_append_left _ h)⟩, ?_⟩
  rw [names, List.filterMap_append]
  intro p hp
  exact (List.mem_append.mp hp).elim (link.active p) (incoming p)

-- No physical heap snapshot or expected result is supplied to run.
-- The schedule only concerns incoming and retained logical owners.
theorem sequence (keys : ∀ x ∈ xs, keyOK x.key) (ready : Ready bank supply n xs)
    (before : Valid bank n src table (pending supply n xs))
    (link : Aligned bank slots n src dst table)
    (ran : PayloadHistory.run supply n src xs = some (last, steps, output))
    (schedule : Schedule bank supply slots n xs ((PayloadReplay.observe steps).payload_cleanup.drop 1)) :
    ∃ actual out,
      run bank supply slots n dst xs = some (actual, moved slots n steps, output) ∧
      Valid bank (n + xs.length) last out [] ∧
      Aligned bank slots (n + xs.length) last actual out := by
  induction xs generalizing n src dst table steps output with
  | nil =>
    simp only [PayloadHistory.run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨dst, table, rfl, before, link⟩
  | cons x xs ih =>
    obtain ⟨key, data, tail⟩ := ready
    rw [pending] at before
    have valid := keys _ (List.mem_cons_self ..)
    obtain ⟨r, next, l, invoked, first, predicted, _, after, _⟩ :=
      PayloadCall.safe before valid key data
    simp only [PayloadHistory.run, first, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨⟨last', rest, replies⟩, restRun, eq, rfl, rfl⟩ := ran
    change last' = last at eq
    subst last'
    change Schedule bank supply slots n (x :: xs)
      (names (inventory next.blocks) :: (PayloadReplay.observe rest).payload_cleanup.drop 1) at schedule
    rw [Schedule] at schedule
    obtain ⟨incoming, ⟨events, arena, keep⟩, future⟩ := schedule
    obtain ⟨owns, here⟩ := head before link incoming
    have distinct := (PlainLayout.arguments link.good owns here).2
    obtain ⟨loaded, added, full⟩ := PlainPool.added link.exact distinct
    obtain ⟨image, live⟩ := PlainPool.represented link.good owns here full
    obtain ⟨r', mid, labels, actual, invoked2, done, called, cells, _, ok, released⟩ :=
      PlainMove.call before valid key data link.shape link.bound link.layout image distinct
    have agree := Option.some.inj (done.symm.trans first)
    rw [Prod.mk.injEq, Prod.mk.injEq] at agree
    obtain ⟨eq, eqLog, same⟩ := agree
    subst mid labels
    have balance := List.perm_append_comm.trans (PayloadBalance.partition before.covers predicted)
    have clean := PlainPool.consumed full live balance released
    have retained (p : Nat) (hit : p ∈ names (inventory next.blocks)) :
        Resident (slots n) bank p := by
      apply here
      apply (balance.filterMap PayloadC.owner).symm.subset
      rw [List.filterMap_append]
      exact List.mem_append_right _ hit
    have active := fun p hp => (PlainPreserve.resident link.good arena (retained p hp) (keep p hp)).1
    have bytes := preserved link.good arena retained keep
      (fun raw h => after.owns.stored raw (List.mem_append_left _ h)) clean
    have movedCells : view actual.blocks = chains (base (slots (n+1))) (view next.blocks) :=
      cells.trans (PlainPreserve.chains link.good arena retained keep)
    have result : r' = r := Option.some.inj (invoked2.symm.trans invoked)
    subst r'
    have linked : Aligned bank slots (n+1) next actual r.state :=
      ⟨Arena.safe link.good arena, PlainMove.shape ok.covers, ok.bound, movedCells, active, bytes⟩
    obtain ⟨final, out, runRest, good, aligned⟩ :=
      ih (fun _ hy => keys _ (List.mem_cons_of_mem _ hy)) tail after linked restRun future
    rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
    refine ⟨final, out, ?_, good, aligned⟩
    simp only [run, added, Option.bind_eq_bind, Option.bind_some, called, runRest, moved, cells]
    rfl

private theorem finish (before : Valid bank n src table []) (link : Aligned bank slots n src dst table) :
    ∃ free, PayloadCleanup.close dst = some (free, (fun _ => none), inventory dst.blocks) ∧
      (∀ i p, GrowHeap.live (dst.blocks i) = some p → free p = none) ∧
      (∀ p, (∀ i, GrowHeap.live (dst.blocks i) ≠ some p) → free p = dst.buckets p) := by
  have owns := before.owns
  rw [List.append_nil] at owns
  obtain ⟨image, live⟩ := PlainPool.represented link.good owns link.active link.exact
  have entire : PlainEdit.ValidImage bank dst.pool (base (slots n)) (inventory src.blocks ++ []) := by
    rw [List.append_nil]
    exact image
  have covered := PlainMove.recover before.covers link.shape link.layout entire
  obtain ⟨free, done, gone, frame⟩ := TableDrop.cleanup covered
  have same := PlainMove.contents link.layout
  rw [← same] at live
  have drained : PayloadPool.drain dst.pool (inventory dst.blocks) = some (fun _ => none) := by
    rw [PayloadPool.finish live]
    congr 1
    funext p
    rw [same]
    change (if p ∈ PlainPool.addresses (slots n) (inventory src.blocks) then none else dst.pool p) = none
    rw [link.exact p]
    split <;> rfl
  refine ⟨free, ?_, gone, frame⟩
  simp [PayloadCleanup.close, done, PayloadCleanup.nested_eq, PayloadRead.cleanup, drained]

theorem from_empty {h : Heap} (keys : ∀ x ∈ xs, keyOK x.key) (ready : Ready bank supply n xs)
    (unique : (names (pending supply n xs)).Nodup) (bound : Bounded h n)
    (good : Arena.Good (slots n))
    (ran : PayloadHistory.run supply n (PayloadCleanup.start h bank) xs = some (last, steps, output))
    (schedule : Schedule bank supply slots n xs ((PayloadReplay.observe steps).payload_cleanup.drop 1)) :
    ∃ actual free,
      run bank supply slots n (PayloadCleanup.start h (fun _ => none)) xs =
        some (actual, moved slots n steps, output) ∧
      PayloadCleanup.close actual = some (free, (fun _ => none), inventory actual.blocks) ∧
      (∀ i p, GrowHeap.live (actual.blocks i) = some p → free p = none) ∧
      (∀ p, (∀ i, GrowHeap.live (actual.blocks i) ≠ some p) → free p = actual.buckets p) := by
  have init := TableArena.initial (BucketLayout.pair (TableABI.Stored bank)) h
  have emptyView : view TableArena.empty = fun _ => [] := by
    funext i
    apply List.eq_nil_of_length_eq_zero
    exact PayloadEdits.count (init.stored i)
  have empty : inventory TableArena.empty = [] := by
    rw [PayloadBalance.inventory_eq, emptyView, PayloadBalance.flatten, DropC.order]
    rfl
  have valid : Valid bank n (PayloadCleanup.start h bank) initial (pending supply n xs) := by
    refine ⟨HistoryTable.initial_sound, bound, init, ?_⟩
    change Owns bank bank (inventory TableArena.empty ++ _)
    rw [empty, List.nil_append]
    exact ⟨unique, PayloadInput.stored ready, fun _ _ => rfl⟩
  have link : Aligned bank slots n (PayloadCleanup.start h bank)
      (PayloadCleanup.start h (fun _ => none)) initial := by
    refine ⟨good, PlainMove.shape init, bound, ?_, ?_, ?_⟩
    · change view TableArena.empty = chains _ (view TableArena.empty)
      rw [emptyView]
      rfl
    · simp [PayloadCleanup.start, empty, names]
    · simp [PayloadCleanup.start, empty, Exact, PlainPool.addresses, names]
  obtain ⟨actual, out, execution, after, aligned⟩ := sequence keys ready valid link ran schedule
  obtain ⟨free, closing⟩ := finish after aligned
  exact ⟨actual, free, execution, closing⟩

run_cmd do
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``from_empty

end NativeProof.PlainHistory
