import HeaderPlan
import HeaderGrow
import HeaderWords
import TransferTrace

/-!
Inline stores from the direct C calls. The allocation tick alone cannot
distinguish a length increment before an append from one after it. Count
completed entry transfers too. Keep the pointer assignment on a refused
reservation or with spare capacity even when the pointer is unchanged.
-/
namespace NativeProof.HeaderTrace
open HeaderPlan (Edit plan)
open HeaderWords (Value)
open Arena (Event)
open ArenaTrace (Groups)
open TransferRange (Sample)

structure Write where
  site : Nat
  tick : Nat
  completed : Nat
  addr : Nat
  value : Nat
  ok : Nat
  deriving DecidableEq, Repr

structure Capture where
  table : Nat
  start : Nat
  before : List Value
  writes : List Write
  finish : Nat
  after : List Value
  deriving DecidableEq, Repr

def Write.item (w : Write) := (w.tick + w.completed, (w.addr, w.value))
def Capture.items (c : Capture) := c.writes.map Write.item
def Capture.words (c : Capture) := c.items.map Prod.snd

def granted (e : Edit) (es : List Event) : Option Nat :=
  if e.fresh = 0 then none else
  match es[e.tick]? with
  | some (.grant b) => some b.base
  | _ => none

-- Check both operands of growth, including the actual address released
-- before the old pointer word is overwritten.
abbrev Allocation (e : Edit) (es : List Event) (old : Nat) :=
  if e.fresh = 0 then True else
    es[e.tick]? = some (.grant ⟨e.fresh, (granted e es).getD 0, 48*e.capacity⟩) ∧
    (e.old ≠ 0 → es[e.tick+1]? = some (.free ⟨e.old, old, 48*e.cap⟩))

def expected (e : Edit) (p old : Nat) (fresh : Option Nat) : List Write :=
  let t := e.ready
  let copied := if e.fresh ≠ 0 ∧ e.old ≠ 0 then 1 else 0
  if e.kind = 1 then [⟨1, t, 0, p, old, 0⟩]
  else if e.kind = 2 then
    (if e.fresh = 0 then [] else [⟨0, t, copied, p+16, e.capacity, 0⟩]) ++
      [⟨1, t, copied, p, fresh.getD old, 1⟩, ⟨2, t, copied+1, p+8, e.len+1, 0⟩]
  else if e.kind = 3 then [⟨3, t, 2, p+8, e.len-1, 0⟩] else []

def projected (e : Edit) (p old : Nat) (fresh : Option Nat) : List (Nat × Nat) :=
  if e.kind = 1 ∨ e.kind = 2 then
    (HeaderGrow.writes e.len e.cap old fresh).map fun w => (p + w.1, w.2)
  else if e.kind = 3 then [(p+8, e.len-1)] else []

-- The explicit trace uses addresses and ticks. Its projection to the
-- address/value pairs is exactly the sequence of stores of the helper.
theorem projection {e : Edit} (valid : e.valid = true) (p old : Nat) (fresh : Option Nat)
    (presence : fresh = none ↔ e.fresh = 0) :
    ((expected e p old fresh).map Write.item).map Prod.snd = projected e p old fresh := by
  simp only [Edit.valid, decide_eq_true_eq] at valid
  obtain ⟨_, room, small, _, _, grant, denied, _⟩ := valid
  by_cases fail : e.kind = 1
  · have full := denied fail
    have no : e.fresh = 0 := by omega
    rw [expected, if_pos fail, projected, if_pos (.inl fail), full, presence.mpr no, HeaderGrow.refused old small]
    rfl
  by_cases append : e.kind = 2
  · by_cases has : e.fresh = 0
    · have lt : e.len < e.cap := by omega
      rw [expected, if_neg fail, if_pos append, projected, if_pos (show e.kind = 1 ∨ e.kind = 2 from .inr append), presence.mpr has,
        HeaderGrow.spare old none lt small]
      simp only [if_pos has]
      rfl
    · have full := (grant.mp has).2
      cases fresh with
      | none => exact (has (presence.mp rfl)).elim
      | some q =>
        rw [expected, if_neg fail, if_pos append, projected, if_pos (show e.kind = 1 ∨ e.kind = 2 from .inr append), full,
          HeaderGrow.granted old q small]
        simp only [Edit.capacity, if_neg has]
        rfl
  · rw [expected, if_neg fail, if_neg append, projected, if_neg (show ¬(e.kind = 1 ∨ e.kind = 2) by omega)]
    split <;> rfl

abbrev Timed (table : Nat) (es : List Event) (data : List Sample) (w : Write) :=
  table ≤ w.addr ∧ w.addr + 8 ≤ table+96 ∧ w.tick ≤ es.length ∧ w.completed ≤ data.length ∧
  (∀ a ∈ data.take w.completed, a.tick ≤ w.tick) ∧
  (∀ a ∈ data.drop w.completed, w.tick ≤ a.tick)

abbrev Matches (table : Nat) (e : Edit) (caller : Nat) (es : List Event)
    (f : PlainTrace.Frame) (data : List Sample) (c : Capture) :=
  c.table = table ∧ f.table = table ∧ c.start = e.tick ∧ c.finish + caller = es.length ∧
  e.ready ≤ c.finish ∧ f.selected.addr = table + e.slot*24 ∧
  c.before[e.slot]? = some ⟨f.selected.ptr, e.len, e.cap⟩ ∧
  f.selected.len = e.len ∧ f.selected.cap = e.cap ∧
  Allocation e es f.selected.ptr ∧
  c.writes = expected e f.selected.addr f.selected.ptr (granted e es) ∧
  (∀ w ∈ c.writes, Timed table es data w) ∧
  c.items.Pairwise (fun x y => x.1 ≤ y.1) ∧
  HeaderWords.replay table c.before c.words = some c.after

def test (table : Nat) (e : Edit) (caller : Nat) (es : List Event)
    (f : PlainTrace.Frame) (data : List Sample) (c : Capture) :=
  decide (Matches table e caller es f data c)

def callers := PayloadReplay.recorded.calls.map fun r => r.caller.length

def walk (table : Nat) (image : List Value) :
    List Edit → List Nat → Groups → List PlainTrace.Frame → List (List Sample) → List Capture → Bool
  | [], [], [], [], [], [] => true
  | e :: edits, k :: ks, es :: calls, f :: fs, data :: ts, c :: cs =>
    decide (c.before = image) && test table e k es f data c &&
    walk table c.after edits ks calls fs ts cs
  | _, _, _, _, _, _ => false

def check (table : Nat) := walk table HeaderWords.zero plan callers

variable {table : Nat} {e : Edit} {k : Nat} {es : List Event} {f : PlainTrace.Frame}
  {data : List Sample} {c : Capture} {cs : List Capture} {calls : Groups}
  {fs : List PlainTrace.Frame} {ts : List (List Sample)} {image : List Value}

theorem stores (valid : e.valid = true) (row : Matches table e k es f data c) :
    c.words = projected e f.selected.addr f.selected.ptr (granted e es) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, alloc, same, _⟩ := row
  have present : granted e es = none ↔ e.fresh = 0 := by
    by_cases h : e.fresh = 0
    · simp [granted, h]
    · simp only [Allocation, if_neg h] at alloc
      unfold granted
      rw [if_neg h, alloc.1]
      simp [h]
  rw [Capture.words, Capture.items, same, projection valid _ _ _ present]

theorem order (row : Matches table e k es f data c) :
    c.items.Pairwise (fun x y => x.1 ≤ y.1) ∧
    ∀ w ∈ c.items, w.1 ≤ es.length + data.length ∧
      table ≤ w.2.1 ∧ w.2.1+8 ≤ table+96 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, timed, sorted, _⟩ := row
  refine ⟨sorted, ?_⟩
  intro item mem
  obtain ⟨w, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨lo, hi, tick, copied, _⟩ := timed w inside
  exact ⟨Nat.add_le_add tick copied, lo, hi⟩

theorem atCall {edits : List Edit} {ks : List Nat} {i : Nat}
    (ok : walk table image edits ks calls fs ts cs = true) (active : edits[i]? = some e) :
    ∃ k es f data c, ks[i]? = some k ∧ calls[i]? = some es ∧ fs[i]? = some f ∧
      ts[i]? = some data ∧ cs[i]? = some c ∧ Matches table e k es f data c := by
  induction edits generalizing image i ks calls fs ts cs with
  | nil => simp at active
  | cons x xs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      cases calls with
      | nil => contradiction
      | cons es calls =>
        cases fs with
        | nil => contradiction
        | cons f fs =>
          cases ts with
          | nil => contradiction
          | cons data ts =>
            cases cs with
            | nil => contradiction
            | cons c cs =>
              simp only [walk, Bool.and_eq_true, test, decide_eq_true_eq] at ok
              cases i with
              | zero =>
                cases Option.some.inj active
                exact ⟨k, es, f, data, c, rfl, rfl, rfl, rfl, rfl, ok.1.2⟩
              | succ i => exact ih (i := i) (ks := ks) (calls := calls) (fs := fs) (ts := ts) (cs := cs) ok.2 active

def Verified (table : Nat) (calls : Groups) (fs : List PlainTrace.Frame)
    (ts : List (List Sample)) (cs : List Capture) : Prop :=
  ∀ (i : Nat) (e : Edit), plan[i]? = some e →
    ∃ k es f data c, callers[i]? = some k ∧ calls[i]? = some es ∧ fs[i]? = some f ∧
      ts[i]? = some data ∧ cs[i]? = some c ∧ Matches table e k es f data c ∧
      c.words = projected e f.selected.addr f.selected.ptr (granted e es)

theorem verify (ok : check table calls fs ts cs = true) : Verified table calls fs ts cs := by
  intro i e active
  obtain ⟨k, es, f, data, c, h, h1, h2, h3, h4, checked⟩ := atCall ok active
  have valid := List.all_eq_true.mp HeaderPlan.growth.1 e (List.mem_of_getElem? active)
  exact ⟨k, es, f, data, c, h, h1, h2, h3, h4, checked, stores valid checked⟩

run_cmd do
  checkNativeProofAxioms ``projection
  checkNativeProofAxioms ``stores
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``atCall
  checkNativeProofAxioms ``verify

end NativeProof.HeaderTrace
