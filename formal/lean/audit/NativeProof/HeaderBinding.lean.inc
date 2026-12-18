import HeaderPlan
import HeaderWords

/-!
At the end of each direct call resolve all four logical bucket names
against that prefix of the actual allocation stream. An empty bucket
with spare capacity still has a live range. Its final removal cannot
convert it into an unallocated zero header.
-/
namespace NativeProof.HeaderBinding
open Arena (State Block Good Contains run empty)
open ArenaBytes (Heap Represents applyEvent blank)
open ArenaTrace (Groups)
open HeaderPlan (Header Image history)
open HeaderWords (Value)
open ObservedHistory (index)

def block (h : Header) (v : Value) : Block := ⟨h.buffer, v.ptr, v.cap * 48⟩

abbrev Matches (s : State) (h : Header) (v : Value) :=
  v.len = h.len ∧ v.cap = h.cap ∧ v.len ≤ v.cap ∧
  if h.buffer = 0 then v = ⟨0,0,0⟩ else block h v ∈ s.live

abbrev Snapshot (s : State) (t : Image) (vs : List Value) :=
  vs.length = 4 ∧ ∀ i : Fin 4,
    Matches s (index t i) (vs[i.val]?.getD ⟨0,0,0⟩)

def walk (s : State) : Groups → List Image → List (List Value) → Bool
  | [], [], [] => true
  | es :: calls, t :: ts, vs :: images =>
    match run s es with
    | none => false
    | some next => decide (Snapshot next t vs) && walk next calls ts images
  | _, _, _ => false

def check (calls : Groups) (images : List (List Value)) : Bool :=
  decide (calls.map (List.map ArenaTrace.action) = ArenaTrace.plan) &&
    walk empty calls history images

-- The width includes all slots, even when there are no live entries.
structure Allocation (s : State) (m : Heap) (h : Header) (v : Value) : Prop where
  live : block h v ∈ s.live
  positive : 0 < v.ptr ∧ v.ptr % 8 = 0 ∧ 0 < v.cap
  full : ArenaLifetime.access s (block h v) 0 (v.cap * 48) = some v.ptr
  limit : v.ptr + v.cap * 48 ≤ 2^64
  unique : ∀ b ∈ s.live, b.serial = h.buffer → b = block h v
  bytes : ∀ j, j < v.cap * 48 → m (v.ptr + j) = some (block h v) ∧
    ∀ b ∈ s.live, Contains b (v.ptr + j) → b = block h v

structure Bound (s : State) (m : Heap) (h : Header) (v : Value) : Prop where
  fits : HeaderWords.Fits v
  dimensions : v.len = h.len ∧ v.cap = h.cap ∧ v.len ≤ v.cap
  zero : h.buffer = 0 ↔ v = ⟨0,0,0⟩
  allocated : h.buffer ≠ 0 → Allocation s m h v

variable {s : State} {h : Header} {v : Value} {m : Heap} {t : Image}
  {calls : Groups} {ts : List Image} {images : List (List Value)} {vs : List Value}

theorem owns (ok : Good s) (rep : Represents m s) (live : block h v ∈ s.live) :
    Allocation s m h v := by
  obtain ⟨ptr, align, width, last⟩ := (ok.checked _ live).1
  simp only [block] at ptr align width last
  have access : ArenaLifetime.access s (block h v) 0 (v.cap * 48) = some v.ptr := by
    simp only [ArenaLifetime.access, live, width, Nat.zero_add]
    simp [block]
  refine ⟨live, ⟨ptr, align, by omega⟩, access, last, ?_,
    (ArenaLifetime.bytes ok rep access).2.2.2⟩
  intro b mem serial
  by_cases eq : b = block h v
  · exact eq
  · exact ((ok.separate _ mem _ live eq).1 serial).elim

theorem bound (ok : Good s) (rep : Represents m s) (hit : Matches s h v) :
    Bound s m h v := by
  obtain ⟨len, cap, room, assigned⟩ := hit
  by_cases zero : h.buffer = 0
  · rw [if_pos zero] at assigned
    subst v
    exact ⟨by unfold HeaderWords.Fits; decide, ⟨len, cap, room⟩,
      ⟨fun _ => rfl, fun _ => zero⟩, fun ne => (ne zero).elim⟩
  rw [if_neg zero] at assigned
  have live := owns ok rep assigned
  have last := live.limit
  have pos := live.positive.2.2
  refine ⟨by unfold HeaderWords.Fits; omega, ⟨len, cap, room⟩, ?_, fun _ => live⟩
  constructor
  · exact fun eq => (zero eq).elim
  · intro eq
    subst v
    contradiction

theorem slot (ok : Good s) (rep : Represents m s) (seen : Snapshot s t vs) (i : Fin 4) :
    ∃ v, vs[i.val]? = some v ∧ Bound s m (index t i) v := by
  have lt : i.val < vs.length := by rw [seen.1]; exact i.isLt
  have hit := seen.2 i
  rw [List.getElem?_eq_getElem lt, Option.getD_some] at hit
  exact ⟨_, List.getElem?_eq_getElem lt, bound ok rep hit⟩

-- A header read from the replayed inline bytes names exactly the
-- same live block as the corresponding logical post-call header.
theorem readback {bytes : TransferBytes.Memory} {table : Nat}
    (ok : Good s) (rep : Represents m s) (seen : Snapshot s t vs)
    (holds : HeaderWords.Represents bytes table vs) (i : Fin 4) :
    ∃ v, HeaderWords.read bytes (table + i.val*24) = some v ∧ Bound s m (index t i) v := by
  obtain ⟨v, hit, valid⟩ := slot ok rep seen i
  exact ⟨v, HeaderWords.readback holds hit, valid⟩

def shapes (vs : List Value) := vs.map fun v => (v.len, v.cap)
def expected (t : Image) := (List.finRange 4).map fun i => ((index t i).len, (index t i).cap)

private theorem dimensions (seen : Snapshot s t vs) : shapes vs = expected t := by
  apply List.ext_getElem (by simp [shapes, expected, seen.1])
  intro j left right
  have lt : j < vs.length := by simpa [shapes] using left
  have hit := seen.2 ⟨j, by omega⟩
  simp only [List.getElem?_eq_getElem lt, Option.getD_some] at hit
  simp only [shapes, expected, List.getElem_map, List.getElem_finRange]
  exact Prod.ext hit.1 hit.2.1

def Coverage (xs : List (Nat × Nat)) :=
  xs.length = 140 ∧ (xs.filter (fun p => p.2 == 0)).length = 18 ∧
  (xs.filter (fun p => p.1 == 0 && p.2 != 0)).length = 16 ∧
  (xs.filter (fun p => p.1 != 0)).length = 106 ∧
  (xs.map (fun p => p.1 * 48)).sum = 7344 ∧ (xs.map (fun p => p.2 * 48)).sum = 13440

theorem counts : Coverage (history.flatMap expected) := by
  unfold Coverage
  decide +kernel

theorem sizes (done : walk s calls ts images = true) :
    calls.length = ts.length ∧ images.length = ts.length ∧
    images.flatMap shapes = ts.flatMap expected := by
  induction calls generalizing s ts images with
  | nil => cases ts <;> cases images <;> simp_all [walk]
  | cons es calls ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases images with
      | nil => contradiction
      | cons vs images =>
        rw [walk] at done
        split at done
        · contradiction
        · rw [Bool.and_eq_true, decide_eq_true_eq] at done
          obtain ⟨a, b, c⟩ := ih done.2
          simp [a, b, c, dimensions done.1]

theorem reached (ok : Good s) (done : walk s calls ts images = true)
    {n : Nat} (atRow : ts[n]? = some t) :
    ∃ mid values, run s (calls.take (n+1)).flatten = some mid ∧ Good mid ∧
      images[n]? = some values ∧ Snapshot mid t values := by
  induction calls generalizing s n ts images with
  | nil => cases ts <;> cases images <;> simp [walk] at done atRow
  | cons es calls ih =>
    cases ts with
    | nil => simp at atRow
    | cons t ts =>
      cases images with
      | nil => contradiction
      | cons vs images =>
        cases ran : run s es with
        | none => simp [walk, ran] at done
        | some next =>
          simp only [walk, ran, Bool.and_eq_true, decide_eq_true_eq] at done
          have good := Arena.safe ok ran
          cases n with
          | zero =>
            cases Option.some.inj atRow
            exact ⟨next, vs, by simpa using ran, good, rfl, done.1⟩
          | succ n =>
            obtain ⟨mid, values, executed, valid, pos, here⟩ := ih good done.2 (n := n) atRow
            refine ⟨mid, values, ?_, valid, pos, here⟩
            rw [List.take_succ_cons, List.flatten_cons, Arena.append, ran, Option.bind_some, executed]

def owners (calls : Groups) (n : Nat) : Heap :=
  (calls.take (n+1)).flatten.foldl applyEvent blank

structure Verified (calls : Groups) (images : List (List Value)) : Prop where
  events : calls.map (List.map ArenaTrace.action) = ArenaTrace.plan
  lengths : calls.length = 35 ∧ images.length = 35
  coverage : Coverage (images.flatMap shapes)
  each : ∀ (n : Nat) (t : Image), history[n]? = some t →
    ∃ mid vs, run empty (calls.take (n+1)).flatten = some mid ∧ Good mid ∧
      images[n]? = some vs ∧ Snapshot mid t vs ∧ Represents (owners calls n) mid ∧
      ∀ i : Fin 4, ∃ v, vs[i.val]? = some v ∧ Bound mid (owners calls n) (index t i) v

theorem verify (ok : check calls images = true) : Verified calls images := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a,b,eq⟩ := sizes ok.2
  refine ⟨ok.1, ⟨a.trans HeaderPlan.replay.2, b.trans HeaderPlan.replay.2⟩,
    eq.symm ▸ counts, ?_⟩
  intro n t pos
  obtain ⟨mid, values, ran, good, atRow, snapshot⟩ := reached Arena.initial ok.2 pos
  have rep : Represents (owners calls n) mid :=
    (ArenaBytes.simulate Arena.initial (h := blank) (by simp [Represents, blank, empty]) ran).2
  exact ⟨mid, values, ran, good, atRow, snapshot, rep, slot good rep snapshot⟩

-- Two allocations of equal size. The first still owns all its bytes
-- after the last removal, even with no live entries.
private def state : State := ⟨2, [⟨1, 1024, 48⟩, ⟨2, 2048, 48⟩]⟩
private def logical : Image := ⟨⟨1,0,1⟩, ⟨2,1,1⟩, ⟨0,0,0⟩, ⟨0,0,0⟩⟩
private def values : List Value := [⟨1024,0,1⟩, ⟨2048,1,1⟩, ⟨0,0,0⟩, ⟨0,0,0⟩]

private def accepts (vs : List Value) := decide (Snapshot state logical vs)

theorem controls :
    accepts values = true ∧
    accepts (values.set 0 ⟨2048,0,1⟩) = false ∧
    accepts (values.set 0 ⟨0,0,0⟩) = false ∧
    accepts (values.set 0 ⟨0,0,1⟩) = false ∧
    accepts (values.set 2 ⟨1024,0,0⟩) = false ∧
    accepts (values.set 1 ⟨2048,0,1⟩) = false ∧
    accepts (values.take 3) = false ∧ accepts (values ++ [⟨0,0,0⟩]) = false ∧
    walk empty [[]] [logical] [values] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``owns
  checkNativeProofAxioms ``bound
  checkNativeProofAxioms ``slot
  checkNativeProofAxioms ``readback
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``sizes
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.HeaderBinding
