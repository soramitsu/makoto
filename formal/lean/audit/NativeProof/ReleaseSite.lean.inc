import ArenaLifetime
import ArenaRecord
import ProvenancePlan

/-!
The raw free hook observes a site, a pointer, a size and an alignment.
The tick counts earlier grants and frees within this call or cleanup.
Resolve its owner from the matched event and check the site against
the displaced buckets, even if an ordinary drop could have released
exactly the same address and size.
-/
namespace NativeProof.ReleaseSite
open Arena (Block Event State Good run empty)
open ArenaTrace (Groups Action action)
open ArenaBytes (applyEvent blank)
open PayloadFixture (supply bank)
open TableReplay (inputs reports)
open ProvenanceOwners (Owner)
open ProvenanceOrder (Op width)

structure Sample where
  tick : Nat
  site : Nat
  ptr : Nat
  size : Nat
  align : Nat
  deriving DecidableEq

-- Payload names are supplied by the caller. Bucket names use the
-- zero-based allocation call and the granted number of bytes.
def catalog : List Owner :=
  (inputs.zip reports).zipIdx.flatMap fun ((x,r), n) =>
    ProvenanceOwners.payloads (PayloadInput.args x (supply n x)) ++ ProvenanceGrowth.grants n r

def owner (serial : Nat) := (catalog[serial-1]?).getD (.payload 0)

def label : Action → Op
  | .grant id _ => .grant (owner id)
  | .free id => .free (owner id)

def intended := ArenaTrace.plan ++ [(ArenaTrace.exits[35]?).getD []]

def site (serial : Nat) := if serial ∈ PayloadLedger.buffers.flatMap (·.retired) then 0 else 1

def alignment (serial : Nat) : Nat :=
  match owner serial with
  | .payload _ => 1
  | .bucket _ _ => 8

def targets (xs : List Action) :=
  xs.filterMap fun a => match a with
  | .grant _ _ => none
  | .free id => some id

-- The role of a release is determined by the original operation
-- and allocation identity, independently of physical addresses.
theorem original :
    ProvenancePlan.compute supply 0 inputs = some (intended.flatten.map label) ∧
    ArenaPlan.valid ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ inputs PayloadLedger.buffers reports = true := by
  rw [ProvenancePlan.compute, TableReplay.confirmed, Option.bind_some]
  exact ⟨by decide +kernel, ArenaPlan.transitions⟩

theorem inventory :
    let ids := (intended.map targets).flatten
    catalog.length = 50 ∧ ids.length = 50 ∧ ids.Nodup ∧
    ids.filter (fun p => site p == 0) = [13, 16, 21] ∧
    (ids.filter (fun p => alignment p == 1)).length = 43 ∧
    ids.filter (fun p => site p == 1 && alignment p == 8) = [2, 28, 6, 8] ∧
    ∀ p ∈ ids, 0 < p ∧ catalog[p-1]? = some (owner p) := by decide +kernel

def observe (tick : Nat) (b : Block) : Sample :=
  ⟨tick, site b.serial, b.base, b.size, alignment b.serial⟩

private def ticked : Event × Nat → Option Sample
  | (.grant _, _) => none
  | (.free b, n) => some (observe n b)

def gather (es : List Event) : List Sample := es.zipIdx.filterMap ticked

def extent : Event → Bool
  | .grant b | .free b => decide (b.size = width bank (owner b.serial))

def check (calls : Groups) (stop : List Event) (records : List (List Sample)) : Bool :=
  decide (records = (calls ++ [stop]).map gather) && (calls.flatten ++ stop).all extent

variable {calls : Groups} {stop es : List Event} {records : List (List Sample)}
  {rs : List Sample} {i j : Nat} {b : Block} {r : Sample}

theorem projected (full : ArenaTrace.full calls stop) :
    (calls ++ [stop]).map (List.map action) = intended := by
  rw [List.map_append, full.1, intended, full.2.1]
  rfl

theorem matching :
    r ∈ gather es ↔ ∃ a, es[r.tick]? = some (.free a) ∧ observe r.tick a = r := by
  constructor
  · intro seen
    obtain ⟨⟨event,n⟩, pos, found⟩ := List.mem_filterMap.mp seen
    have atEvent : es[n]? = some event := List.mem_zipIdx_iff_getElem?.mp pos
    cases event with
    | grant => contradiction
    | free a =>
      have eq : observe n a = r := Option.some.inj found
      subst r
      exact ⟨a, atEvent, rfl⟩
  · rintro ⟨a, pos, eq⟩
    exact List.mem_filterMap.mpr ⟨(.free a, r.tick), List.mem_zipIdx_iff_getElem?.mpr pos,
      congrArg some eq⟩

theorem complete (ok : check calls stop records = true)
    (group : (calls ++ [stop])[i]? = some es) (event : es[j]? = some (.free b)) :
    ∃ samples, records[i]? = some samples ∧ observe j b ∈ samples := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.1, List.getElem?_map, group]
  exact ⟨_, rfl, matching.mpr ⟨b, event, rfl⟩⟩

-- Establish ownership immediately before the address is handed back.
-- The stale-serial conclusion continues to hold after arbitrary later
-- successful arena events, including reuse of these same bytes.
structure Live (pre : List Event) (a : Block) : Prop where
  reached : ∃ s, run empty pre = some s ∧ Good s ∧ a ∈ s.live ∧
    ArenaLifetime.access s a 0 a.size = some a.base ∧
    ∀ tail t, run s (.free a :: tail) = some t → ∀ old : Block, old.serial = a.serial →
      Arena.step t (.free old) = none ∧ ∀ off len, ArenaLifetime.access t old off len = none
  bytes : ∀ p, Arena.Contains a p →
    pre.foldl applyEvent blank p = some a ∧ applyEvent (pre.foldl applyEvent blank) (.free a) p = none

theorem live {pre post : List Event} {endState : State}
    (ran : run empty (pre ++ .free b :: post) = some endState) : Live pre b := by
  obtain ⟨s, start, ok, tail⟩ := Arena.cut Arena.initial ran
  rw [Arena.run, Option.bind_eq_some_iff] at tail
  obtain ⟨mid, freed, _⟩ := tail
  have active : b ∈ s.live := by
    simp only [Arena.step] at freed
    split at freed
    · assumption
    · contradiction
  have size := (ok.checked _ active).1.2.2.1
  have init : ArenaBytes.Represents blank empty := by simp [ArenaBytes.Represents, blank, empty]
  have rep := (ArenaBytes.simulate Arena.initial init start).2
  refine ⟨⟨s, start, ok, active, ?_, fun _ _ done => ArenaLifetime.stale ok done⟩, ?_⟩
  · simp [ArenaLifetime.access, active, size]
  · intro p hit
    exact ⟨(rep p b).mpr ⟨active, hit⟩, if_pos hit⟩

private theorem splitList {α : Type} {xs : List α} {x : α} {n : Nat}
    (hit : xs[n]? = some x) : ∃ rest, xs = xs.take n ++ x :: rest := by
  induction xs generalizing n with
  | nil => simp at hit
  | cons a xs ih =>
    cases n with
    | zero => cases Option.some.inj hit; exact ⟨xs, rfl⟩
    | succ n =>
      obtain ⟨rest, eq⟩ := ih (n := n) hit
      exact ⟨rest, congrArg (List.cons a) eq⟩

def SafeAt (groups : Groups) (n : Nat) (sample : Sample) : Prop :=
  ∃ row a, groups[n]? = some row ∧ row[sample.tick]? = some (Event.free a) ∧
    observe sample.tick a = sample ∧ a.size = width bank (owner a.serial) ∧
    Live ((groups.take n).flatten ++ row.take sample.tick) a

theorem safe (full : ArenaTrace.full calls stop) (ok : check calls stop records = true)
    (group : records[i]? = some rs) (sample : r ∈ rs) : SafeAt (calls ++ [stop]) i r := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.1, List.getElem?_map] at group
  obtain ⟨row, pos, rfl⟩ := Option.map_eq_some_iff.mp group
  obtain ⟨a, index, same⟩ := matching.mp sample
  have ran : run empty (calls ++ [stop]).flatten = some ⟨50, []⟩ := by
    rw [List.flatten_append, List.flatten_singleton]
    exact full.2.2
  have count := ok.2
  rw [show calls.flatten ++ stop = (calls ++ [stop]).flatten by simp] at count
  have fits := List.all_eq_true.mp count (.free a) (List.mem_flatten.mpr
    ⟨row, List.mem_of_getElem? pos, List.mem_of_getElem? index⟩)
  refine ⟨row, a, pos, index, same, of_decide_eq_true fits, ?_⟩
  obtain ⟨later, parts⟩ := splitList pos
  obtain ⟨tail, rest⟩ := splitList index
  rw [parts, List.flatten_append, List.flatten_cons, rest, List.append_assoc, List.cons_append,
    ← List.append_assoc] at ran
  exact live ran

def role (sample : Sample) := (sample.site, sample.align)

def expectedRoles := (intended.map targets).flatten.map (fun id => (site id, alignment id))

private theorem eraseTick (xs : List Event) (n : Nat) :
    ((xs.zipIdx n).filterMap ticked).map role =
      (targets (xs.map action)).map (fun id => (site id, alignment id)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons e xs ih =>
    unfold targets at *
    cases e <;> simp only [List.zipIdx_cons, List.filterMap_cons, List.map_cons,
      ticked, action, role, observe, ih]

theorem roles (full : ArenaTrace.full calls stop) (ok : check calls stop records = true) :
    records.flatten.map role = expectedRoles := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.1, List.map_flatten, expectedRoles, ← projected full, List.map_flatten]
  simp only [List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro xs _
  exact eraseTick xs 0

structure Verified (calls : Groups) (stop : List Event) (records : List (List Sample)) : Prop where
  execution : ArenaTrace.full calls stop
  planned : ProvenancePlan.compute supply 0 inputs = some ((calls ++ [stop]).flatten.map (label ∘ action))
  observed : records = (calls ++ [stop]).map gather
  phases : records.flatten.map role = expectedRoles
  total : records.flatten.length = 50
  every : ∀ (i : Nat) (rs : List Sample), records[i]? = some rs → ∀ r ∈ rs, SafeAt (calls ++ [stop]) i r
  allFrees : ∀ (i : Nat) (es : List Event), (calls ++ [stop])[i]? = some es →
    ∀ (j : Nat) (b : Block), es[j]? = some (Event.free b) →
    ∃ rs, records[i]? = some rs ∧ observe j b ∈ rs

theorem verify (full : ArenaTrace.full calls stop) (ok : check calls stop records = true) :
    Verified calls stop records := by
  have same := roles full ok
  refine ⟨full, ?_, ?_, same, ?_, fun _ _ atRow _ seen => safe full ok atRow seen,
    fun _ _ group _ _ hit => complete ok group hit⟩
  · rw [← List.map_map, List.map_flatten, projected full]
    exact original.1
  · rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  · have eq := congrArg List.length same
    rw [List.length_map, expectedRoles, List.length_map] at eq
    exact eq.trans inventory.2.1

-- The same 48-byte extent and alignment occur both at bucket growth
-- and ordinary destruction. The release on call 10 is at growth.
private def fixture := (ArenaRecord.calls ++ [ArenaRecord.finalDrops]).map gather
private def test := check ArenaRecord.calls ArenaRecord.finalDrops
private def displaced : Sample := ⟨2, 0, 3840, 48, 8⟩

theorem controls :
    test fixture = true ∧
    fixture[9]? = some [displaced] ∧
    test (fixture.set 9 [{displaced with site := 1}]) = false ∧
    test (fixture.set 9 [{displaced with tick := 1}]) = false ∧
    test (fixture.set 9 [{displaced with ptr := 4608}]) = false ∧
    test (fixture.set 9 [{displaced with size := 96}]) = false ∧
    test (fixture.set 9 [{displaced with align := 1}]) = false ∧
    test (fixture.set 9 [displaced, displaced]) = false ∧
    test (fixture.set 9 []) = false ∧
    test (fixture.set 6 [⟨2, 1, 3456, 1, 1⟩, ⟨3, 1, 3072, 1, 1⟩]) = false ∧
    test (fixture.take 35) = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``original
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``matching
  checkNativeProofAxioms ``complete
  checkNativeProofAxioms ``live
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``roles
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.ReleaseSite
