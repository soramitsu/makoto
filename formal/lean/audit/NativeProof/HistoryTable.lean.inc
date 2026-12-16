import TableUpdates

/-!
A table carried between public operations. The bounds used by the Core
search proof must hold again after each operation. A failed append carries
back the table returned by the actual projected write.
-/
namespace NativeProof.HistoryTable
open GetAllocation SearchRead SearchExecution TableUpdates
open WideReserve (slots interpPlan)

def keyOK (k : Bytes) : Prop :=
  (∀ x ∈ k, 0 ≤ x ∧ x ≤ 255) ∧ k.length < 2 ^ 64

structure TableState where
  buckets : Buckets
  capacity : Fin 4 → Nat

def initial : TableState := ⟨empty, fun _ => 0⟩

structure Sound (t : TableState) : Prop where
  placed : valid t.buckets
  room : ∀ i, (t.buckets i).length ≤ t.capacity i
  budget : ∀ i, t.capacity i ≤ slots 48
  keys : ∀ i, ∀ e ∈ t.buckets i, keyOK e.1

theorem initial_sound : Sound initial :=
  ⟨empty_valid, fun _ => Nat.le_refl _, fun _ => Nat.zero_le _, by simp [initial, empty]⟩

theorem searchable {t : TableState} {k : Bytes} (good : Sound t) (key : keyOK k) :
    Searchable t.buckets k := by
  have h := Nat.le_trans (good.room (bucket k)) (good.budget (bucket k))
  exact ⟨key.1, key.2, Nat.lt_of_le_of_lt h (by decide), fun e he => (good.keys _ e he).2⟩

abbrev Contents := Bytes → Option Bytes

def set (m : Contents) (k : Bytes) (v : Option Bytes) : Contents :=
  fun q => if q = k then v else m q

def contents (t : TableState) : Contents := view t.buckets

def needsSlot (old data : Option Bytes) := old.isNone && data.isSome

-- reserve is invoked only for insertion of a new key. The failure index
-- has already been translated to the answer at this particular request.
structure Space where
  ok : Bool
  cap : Nat
  calls : List Nat

def space (len cap : Nat) (need deny : Bool) : Space :=
  if need then
    match interpPlan len cap 1 48 with
    | .fits => ⟨true, cap, []⟩
    | .refuse => ⟨false, cap, []⟩
    | .request n => ⟨!deny, if deny then cap else n, [n * 48]⟩
  else ⟨true, cap, []⟩

theorem space_sound (len cap : Nat) (need deny : Bool)
    (room : len ≤ cap) (budget : cap ≤ slots 48) :
    let p := space len cap need deny
    cap ≤ p.cap ∧ p.cap ≤ slots 48 ∧
    (p.ok = false → p.cap = cap ∧ need = true) ∧
    (p.ok = true → len + need.toNat ≤ p.cap) := by
  have fits : len + 1 < 2 ^ 64 := by
    have : slots 48 < 2 ^ 64 - 1 := by decide
    omega
  cases need with
  | false => simp [space, budget, room]
  | true =>
    simp only [space, if_true, interpPlan, ByteReserve.checkedAdd, if_pos fits, Bool.toNat_true]
    by_cases ready : len + 1 ≤ cap
    · simp [ready, budget]
    by_cases cost : len + 1 ≤ slots 48
    · by_cases twice : cap ≤ slots 48 / 2 ∧ cap * 2 > len + 1 <;>
        cases deny <;> simp [ready, cost, twice] <;> omega
    · simp [ready, cost, budget]

theorem full_limit (deny : Bool) :
    space (slots 48) (slots 48) true deny = ⟨false, slots 48, []⟩ := by
  cases deny <;> rfl

-- A modification or removal at any index cannot introduce a new key.
private theorem edited_keys (xs : Chain) (j : Nat) (v : Option Bytes)
    (keys : ∀ e ∈ xs, keyOK e.1) (k : Bytes) :
    ∀ e ∈ patch xs k v (some j), keyOK e.1 := by
  induction xs generalizing j with
  | nil => cases v <;> simp [patch]
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at keys
    cases j with
    | zero => cases v <;> simp [patch, List.modify, keys.1] <;> exact fun a b h => keys.2 (a, b) h
    | succ j =>
      have tail := ih j keys.2
      cases v <;> simp [patch, List.modify, keys.1] at tail ⊢ <;> exact tail

theorem change_bounds (t : TableState) (k : Bytes) (v : Option Bytes)
    (good : Sound t) (key : keyOK k) :
    let xs := t.buckets (bucket k)
    (change xs k v).length ≤ xs.length + (needsSlot (contents t k) v).toNat ∧
      ∀ e ∈ change xs k v, keyOK e.1 := by
  have keys := good.keys (bucket k)
  simp only [contents, view_eq _ good.placed, change]
  cases pos : find (t.buckets (bucket k)) k with
  | none =>
    have absent : first (t.buckets (bucket k)) k = none := by simpa [first] using (miss _ _).mp pos
    cases v with
    | none => exact ⟨by simp [patch, needsSlot], keys⟩
    | some data =>
      refine ⟨by simp [patch, needsSlot, absent], fun e he => ?_⟩
      rcases List.mem_append.mp he with old | new
      · exact keys _ old
      · rw [List.mem_singleton.mp new]; exact key
  | some i =>
    obtain ⟨hi, _, hit, _⟩ := found _ _ _ pos
    refine ⟨?_, edited_keys _ i v keys k⟩
    cases v <;> simp [patch, needsSlot, hit, List.length_eraseIdx, hi] <;> omega

def setCap (t : TableState) (k : Bytes) (cap : Nat) (b : Buckets) : TableState :=
  ⟨b, fun j => if j = bucket k then cap else t.capacity j⟩

theorem write_bounds (t : TableState) (k : Bytes) (v : Option Bytes)
    (good : Sound t) (key : keyOK k) (cap : Nat)
    (room : (t.buckets (bucket k)).length + (needsSlot (contents t k) v).toNat ≤ cap)
    (budget : cap ≤ slots 48) :
    Sound (setCap t k cap (updated t.buckets k v)) := by
  obtain ⟨len, keys⟩ := change_bounds t k v good key
  refine ⟨(update_law _ k v good.placed).1, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = bucket k
    · simpa [setCap, updated, putChain, h] using Nat.le_trans len room
    · simpa [setCap, updated, putChain, h] using good.room i
  · intro i
    by_cases h : i = bucket k <;> simp [setCap, h, budget, good.budget]
  · intro i
    by_cases h : i = bucket k
    · simpa [setCap, updated, putChain, h] using keys
    · simpa [setCap, updated, putChain, h] using good.keys i

structure TableRun where
  state : TableState
  reply : Except Unit (Option Bytes)
  calls : List Nat

def update (t : TableState) (k : Bytes) (data : Option Bytes) (deny : Bool) :
    Option TableRun := do
  let old ← lookup t.buckets k
  let slot := bucket k
  let p := space (t.buckets slot).length (t.capacity slot) (needsSlot old data) deny
  let (next, reply) ← write t.buckets k data p.ok
  return ⟨setCap t k p.cap next, reply, p.calls⟩

-- The postcondition exposes the previous bytes as well as the new map.
-- On refusal it requires the exact chains and capacities.
def Outcome (t : TableState) (k : Bytes) (data : Option Bytes) (r : TableRun) : Prop :=
  match r.reply with
  | .error _ => r.state = t
  | .ok old => Sound r.state ∧ old = contents t k ∧
      contents r.state = set (contents t) k data ∧ (∀ i, t.capacity i ≤ r.state.capacity i)

private theorem original (t : TableState) (k : Bytes) :
    setCap t k (t.capacity (bucket k)) t.buckets = t := by
  have cap : (fun j => if j = bucket k then t.capacity (bucket k) else t.capacity j) = t.capacity := by
    funext j
    split <;> simp_all
  simp [setCap, cap]

theorem update_sound (t : TableState) (k : Bytes) (data : Option Bytes) (deny : Bool)
    (good : Sound t) (key : keyOK k) : ∃ r, update t k data deny = some r ∧ Outcome t k data r := by
  let demand := needsSlot (contents t k) data
  let p := space (t.buckets (bucket k)).length (t.capacity (bucket k)) demand deny
  obtain ⟨larger, bound, failed, ok⟩ :=
    space_sound _ _ demand deny (good.room (bucket k)) (good.budget (bucket k))
  have fits := searchable good key
  simp only [update, read_view _ _ good.placed fits, Option.bind_eq_bind, Option.bind_some,
    write_result _ _ _ _ good.placed fits]
  have refused_iff : refused (contents t k) data p.ok = true ↔ p.ok = false := by
    unfold refused
    change (demand && !p.ok) = true ↔ p.ok = false
    cases h : p.ok with
    | true => simp
    | false => simp [(failed h).2]
  change ∃ r, (do
    let (next, reply) ← some (if refused (contents t k) data p.ok then (t.buckets, Except.error ())
      else (updated t.buckets k data, Except.ok (contents t k)))
    pure (TableRun.mk (setCap t k p.cap next) reply p.calls)) = some r ∧ Outcome t k data r
  by_cases blocked : p.ok = false
  · rw [if_pos (refused_iff.mpr blocked)]
    refine ⟨_, rfl, ?_⟩
    change setCap t k p.cap t.buckets = t
    rw [(failed blocked).1, original]
  · rw [if_neg (mt refused_iff.mp blocked)]
    refine ⟨_, rfl, ?_⟩
    have yes : p.ok = true := by simpa using blocked
    refine ⟨write_bounds t k data good key _ (ok yes) bound, rfl,
      funext (update_law _ _ _ good.placed).2, ?_⟩
    intro i
    change t.capacity i ≤ if i = bucket k then p.cap else t.capacity i
    split
    · subst i; exact larger
    · exact Nat.le_refl _

run_cmd do
  checkNativeProofAxioms ``initial_sound
  checkNativeProofAxioms ``searchable
  checkNativeProofAxioms ``space_sound
  checkNativeProofAxioms ``full_limit
  checkNativeProofAxioms ``change_bounds
  checkNativeProofAxioms ``write_bounds
  checkNativeProofAxioms ``update_sound

end NativeProof.HistoryTable
