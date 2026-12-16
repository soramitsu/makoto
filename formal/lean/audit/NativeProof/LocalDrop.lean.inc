import LocalPlan
import LocalLive
import HeaderOrder

/-!
The vector destructor runs even for an empty value. Only a nonempty
descriptor consumes a release event. Check the entry and key wrappers
at their actual field offsets, then link each vector to the payload
free at its own tick. The final four bucket frees form a separate row.
-/
namespace NativeProof.LocalDrop
open LocalPlan (Row plan)
open LocalLive (Sample)
open PayloadLedger (nonzero)

abbrev Free := ReleaseSite.Sample

structure Drop where
  owner : Nat
  tick : Nat
  ordinal : Nat
  inside : Bool
  deriving DecidableEq

-- On erase the value has been extracted. Drop the old key and the
-- newly installed empty value, then the query and the returned value.
def callee (r : Row) : List Nat :=
  match r.kind with
  | 1 => [r.key, r.value]
  | 3 => [r.key]
  | 4 => [r.first, 0]
  | _ => []

def caller (r : Row) : List Nat :=
  match r.kind with
  | 0 => [r.key]
  | 3 => [r.prior]
  | 4 => [r.key, r.prior]
  | _ => []

-- B and S precede the edit. Before the first callee drop there is
-- one pointer assignment on refusal, two transfers on replacement,
-- or two transfers and a length decrement on erase.
def first (r : Row) :=
  match r.kind with
  | 1 => 3
  | 3 => 4
  | 4 => 5
  | _ => 2

def series (ids : List Nat) (tick ordinal : Nat) (inside : Bool) :=
  ids.zipIdx.map fun (p,k) =>
    let earlier := (nonzero (ids.take k)).length
    Drop.mk p (tick+earlier) (ordinal+earlier) inside

def drops (r : Row) :=
  series (callee r) r.ready (first r) true ++
  series (caller r) r.finish (first r + r.inside.length + 1) false

def marks (i : Nat) := HeaderOrder.expected.filter (fun m => m.row == i+1)

abbrev Phase (i : Nat) (r : Row) (d : Drop) :=
  let endAt := first r + r.inside.length
  (marks i)[endAt]? = some ⟨'E'.toNat, i+1, r.finish, 0⟩ ∧
  (if d.inside then r.ready ≤ d.tick ∧ d.tick ≤ r.finish ∧ d.ordinal ≤ endAt
   else r.finish ≤ d.tick ∧ endAt < d.ordinal) ∧
  (d.owner ≠ 0 →
    (d.inside = true ↔ d.tick < r.finish) ∧
    (ReleaseSite.intended[i]?.bind fun es => es[d.tick]?) = some (.free d.owner) ∧
    (marks i)[d.ordinal]? = some ⟨'F'.toNat, i+1, d.tick, 1⟩)

theorem inventory :
    (plan.flatMap drops).length = 66 ∧
    ((plan.flatMap drops).filter (fun d => d.owner == 0)).length = 23 ∧
    plan.map (fun r => nonzero (callee r)) = plan.map Row.inside ∧
    plan.map (fun r => nonzero (caller r)) = plan.map Row.caller := by
  decide +kernel

theorem schedule :
    ∀ z ∈ plan.zipIdx, ∀ d ∈ drops z.1, Phase z.2 z.1 d := by
  decide +kernel

def vectors (xs : List Sample) := xs.filter (fun a => a.site == 41)

def key (a : Sample) := { a with site := 40 }

def entry (a b : Sample) := { a with site := 39, words := a.words ++ b.words }

-- Rebuild the ordered wrapper observations from vector observations.
-- The key is the first field of the entry. The value starts 24 bytes
-- later and can be dropped one event after the enclosing entry.
def wrap (kind : Nat) (xs : List Sample) : Option (List Sample) :=
  match kind, xs with
  | 0, [a] => some [key a, a]
  | 1, [a,b] => if b.addr = a.addr + 24 then some [entry a b, key a, a, b] else none
  | 2, [] => some []
  | 3, [a,b] => some [key a, a, b]
  | 4, [a,b,c,d] =>
      if b.addr = a.addr + 24 then some [entry a b, key a, a, b, key c, c, d] else none
  | _, _ => none

def release (a : Sample) : Free :=
  let w := a.words.headD 0
  ⟨a.tick, 1, w % 2^64, w / 2^128, 1⟩

def used (xs : List Sample) := (vectors xs).filter (fun a => a.words != [0])
def payloads (rs : List Free) := rs.filter (fun f => f.site == 1)

abbrev Matches (d : Drop) (a : Sample) :=
  a.site = 41 ∧ a.tick = d.tick ∧ a.ordinal = d.ordinal ∧
  (if d.owner = 0 then a.words = [0] else
    let f := release a
    0 < f.ptr ∧ 0 < f.size ∧ f.ptr + f.size ≤ 2^64 ∧
    a.words = [ArenaFields.packed ⟨d.owner, f.ptr, f.size⟩] ∧
    (PayloadFixture.bank d.owner).map List.length = some f.size)

abbrev Exact (r : Row) (xs : List Sample) (rs : List Free) :=
  wrap r.kind (vectors xs) = some (xs.filter fun a => decide (39 ≤ a.site)) ∧
  (drops r).length = (vectors xs).length ∧
  (∀ z ∈ (drops r).zip (vectors xs), Matches z.1 z.2) ∧
  payloads rs = (used xs).map release ∧
  rs.map ReleaseSite.role =
    (if r.ready = r.start + 2 then [(0,8)] else []) ++ List.replicate (r.inside ++ r.caller).length (1,1)

def summary (f : Free) := (f.tick, f.site, f.size, f.align)

abbrev Cleanup (stop : List Free) :=
  stop.map summary = [(0,1,48,8),(1,1,384,8),(2,1,48,8),(3,1,48,8)] ∧
    ∀ f ∈ stop, 0 < f.ptr

abbrev Counts (ls : List (List Sample)) :=
  (ls.flatMap vectors).length = 66 ∧
  ((ls.flatMap vectors).filter (fun a => a.words == [0])).length = 23 ∧
  (ls.flatMap used).length = 43 ∧
  (ls.flatten.filter (fun a => a.site == 39)).length = 15 ∧
  (ls.flatten.filter (fun a => a.site == 40)).length = 35

def check (ls : List (List Sample)) (fs : List (List Free)) :=
  decide (ls.length = 35 ∧ fs.length = 36 ∧ Counts ls ∧
    Cleanup (fs[35]?.getD []) ∧
    ∀ z ∈ plan.zip (ls.zip fs), Exact z.1 z.2.1 z.2.2)

variable {r : Row} {xs : List Sample} {rs : List Free}
  {i k : Nat} {d : Drop} {a : Sample} {ls : List (List Sample)} {fs : List (List Free)}

theorem phase (row : plan[i]? = some r) (hit : (drops r)[k]? = some d) :
    Phase i r d :=
  schedule (r,i) (List.mem_zipIdx_iff_getElem?.mpr row) d (List.mem_of_getElem? hit)

theorem paired (ok : Exact r xs rs) (hit : (drops r)[k]? = some d) :
    ∃ a, (vectors xs)[k]? = some a ∧ Matches d a := by
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp hit
  have enough : k < (vectors xs).length := ok.2.1 ▸ lt
  have both : k < ((drops r).zip (vectors xs)).length := by rw [List.length_zip]; omega
  have seen := ok.2.2.1 _ (List.getElem_mem both)
  rw [List.getElem_zip, same] at seen
  exact ⟨_, List.getElem?_eq_getElem enough, seen⟩

-- The list equality in Exact fixes multiplicity and order. This
-- characterization gives a specific operand behind every free.
theorem complete (ok : Exact r xs rs) (f : Free) :
    f ∈ rs ∧ f.site = 1 ↔
      ∃ a ∈ xs, a.site = 41 ∧ a.words ≠ [0] ∧ release a = f := by
  have link : f ∈ payloads rs ↔ f ∈ rs ∧ f.site = 1 := by simp [payloads]
  rw [← link, ok.2.2.2.1, List.mem_map]
  simp only [used, vectors, List.mem_filter, beq_iff_eq, bne_iff_ne, and_assoc]

theorem released (ok : Exact r xs rs) (member : a ∈ vectors xs)
    (matchWord : Matches d a) (allocated : d.owner ≠ 0) :
    release a ∈ rs ∧
    a.words = [ArenaFields.packed ⟨d.owner, (release a).ptr, (release a).size⟩] := by
  obtain ⟨site, _, _, test⟩ := matchWord
  rw [if_neg allocated] at test
  obtain ⟨positive, _, _, bits, _⟩ := test
  have nonzero : a.words ≠ [0] := by
    intro zero
    simp [release, zero] at positive
  exact ⟨((complete ok _).mpr
    ⟨a, (List.mem_filter.mp member).1, site, nonzero, rfl⟩).1, bits⟩

structure Verified (ls : List (List Sample)) (fs : List (List Free)) : Prop where
  totals : ls.length = 35 ∧ fs.length = 36 ∧ Counts ls
  cleanup : ∃ stop, fs[35]? = some stop ∧ Cleanup stop
  each : ∀ (i : Nat) (r : Row), plan[i]? = some r →
    ∃ xs rs, ls[i]? = some xs ∧ fs[i]? = some rs ∧ Exact r xs rs ∧
      ∀ f : Free, f ∈ rs ∧ f.site = 1 ↔
        ∃ a ∈ xs, a.site = 41 ∧ a.words ≠ [0] ∧ release a = f

theorem verify (ok : check ls fs = true) : Verified ls fs := by
  obtain ⟨len, size, counts, last, all⟩ := of_decide_eq_true ok
  have valid : 35 < fs.length := by omega
  rw [List.getElem?_eq_getElem valid, Option.getD_some] at last
  refine ⟨⟨len, size, counts⟩, ⟨_, List.getElem?_eq_getElem valid, last⟩, ?_⟩
  intro i r row
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp row
  have n := LocalPlan.totals.1
  have both : i < (plan.zip (ls.zip fs)).length := by simp only [List.length_zip]; omega
  have seen := all _ (List.getElem_mem both)
  rw [List.getElem_zip, List.getElem_zip, same] at seen
  exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    seen, complete seen⟩

-- Link the destructor operand to the live allocation immediately
-- before release. A site number alone does not identify the owner.
def Bound (calls : ArenaTrace.Groups) (stop : List Arena.Event) (ls : List (List Sample))
    (fs : List (List Free)) : Prop :=
  ∀ (i k : Nat) (r : Row) (d : Drop), plan[i]? = some r → (drops r)[k]? = some d →
    ∃ xs rs a, ls[i]? = some xs ∧ fs[i]? = some rs ∧ (vectors xs)[k]? = some a ∧
      Phase i r d ∧ Matches d a ∧
      (d.owner = 0 → a.words = [0] ∧ release a ∉ rs) ∧
      (d.owner ≠ 0 → release a ∈ rs ∧
        ∃ es b, (calls ++ [stop])[i]? = some es ∧ es[a.tick]? = some (Arena.Event.free b) ∧
          b.serial = d.owner ∧ a.words = [ArenaFields.packed b] ∧
          ReleaseSite.observe a.tick b = release a ∧
          ReleaseSite.Live (((calls ++ [stop]).take i).flatten ++ es.take a.tick) b)

theorem bind {calls : ArenaTrace.Groups} {stop : List Arena.Event}
    (checked : Verified ls fs) (live : ReleaseSite.Verified calls stop fs) :
    Bound calls stop ls fs := by
  intro i k r d row hit
  obtain ⟨xs, rs, localRow, freeRow, ok, _⟩ := checked.each i r row
  obtain ⟨a, read, matchesDrop⟩ := paired ok hit
  have aligned := phase row hit
  refine ⟨xs, rs, a, localRow, freeRow, read, aligned, matchesDrop, ?_, ?_⟩
  · intro empty
    have zero := matchesDrop.2.2.2
    rw [if_pos empty] at zero
    refine ⟨zero, fun seen => ?_⟩
    obtain ⟨es, b, _, _, eq, _, status⟩ := live.every i rs freeRow _ seen
    obtain ⟨s, _, good, member, _⟩ := status.reached
    have pos := (good.checked b member).1.1
    have same := congrArg ReleaseSite.Sample.ptr eq
    simp [ReleaseSite.observe, release, zero] at same
    omega
  · intro active
    obtain ⟨sent, packed⟩ := released ok (List.mem_of_getElem? read) matchesDrop active
    obtain ⟨es, b, atRow, atTick, site, _, reached⟩ := live.every i rs freeRow _ sent
    have found := (aligned.2.2 active).2.1
    rw [← ReleaseSite.projected live.execution, List.getElem?_map, atRow, Option.map_some,
      Option.bind_some, List.getElem?_map, ← matchesDrop.2.1] at found
    change es[a.tick]? = some (.free b) at atTick
    rw [atTick, Option.map_some, ArenaTrace.action, Option.some.injEq, ArenaTrace.Action.free.injEq] at found
    refine ⟨sent, es, b, atRow, atTick, found, ?_, site, reached⟩
    rw [packed, ← site, ← found]
    rfl

-- Call 9 refuses the append. Its empty value still passes through the
-- vector destructor after the key release and before the return marker.
private def refused : Row := ⟨1,14,0,0,0,1,1,2⟩
private def left : Sample := ⟨41,1,3,64,[ArenaFields.packed ⟨14,4224,1⟩]⟩
private def right : Sample := ⟨41,2,4,88,[0]⟩
private def freed : Free := ⟨1,1,4224,1,1⟩
private def accepts (b : Sample) (rs : List Free) :=
  decide (Exact refused [entry left b, key left, left, b] rs)

theorem controls :
    plan[8]? = some refused ∧ accepts right [freed] = true ∧
    accepts right [] = false ∧ accepts right [freed,freed] = false ∧
    accepts right [{freed with align := 8}] = false ∧
    accepts right [{freed with size := 2}] = false ∧
    accepts right [{freed with ptr := 4232}] = false ∧
    accepts right [{freed with tick := 2}] = false ∧
    accepts {right with addr := 64} [freed] = false ∧
    accepts {right with ordinal := 5} [freed] = false ∧
    accepts {right with words := left.words} [freed] = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``schedule
  checkNativeProofAxioms ``phase
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``complete
  checkNativeProofAxioms ``released
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``bind
  checkNativeProofAxioms ``controls

end NativeProof.LocalDrop
