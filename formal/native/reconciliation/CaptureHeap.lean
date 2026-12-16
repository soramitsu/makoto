import CaptureVector
import DeferredView

/-!
Place the eight relative buffers at the final allocator addresses.
Only initialized bytes are installed. Neither initial memory nor the
allocator supplies any contents for the columns.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def allocation (v : Vectors) (b : Bases) (c : Nat) : Region :=
  ⟨b c, (v c).cap * stride (wide c)⟩

def live (v : Vectors) (b : Bases) (c : Nat) : Region :=
  ⟨b c, (v c).len * stride (wide c)⟩

/-- Safety contract for the successful allocation results. The entire
capacity is reserved, even though the last part may be uninitialized. -/
structure Allocated (v : Vectors) (b : Bases) : Prop where
  fits : ∀ c, c < 8 → (allocation v b c).stop < 2^64
  aligned : ∀ c, c < 8 → (b c).toNat % stride (wide c) = 0
  apart : ∀ c, c < 8 → ∀ d, d < 8 → c ≠ d →
    (allocation v b c).separate (allocation v b d)

def install (v : Vectors) (b : Bases) (m : Memory) (c : Nat) : Memory := fun q =>
  let addr := q.toNat
  if (b c).toNat ≤ addr ∧ addr < (live v b c).stop then
    (v c).bytes (addr - (b c).toNat)
  else m q

def heap (v : Vectors) (b : Bases) (m : Memory) : Memory :=
  (List.range 8).foldl (install v b) m

variable {v : Vectors} {b : Bases} {rows : List Row} {q : Word} {c : Nat}
  {n : Lengths} {m : Memory} {a d : Region}

theorem away (sep : a.separate d) (hit : a.contains q) : ¬d.contains q := by
  unfold Region.contains at *
  unfold Region.separate at sep
  omega

theorem covers (ok : Represents v rows) (hc : c < 8) :
    (live v b c).stop ≤ (allocation v b c).stop := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (ok c hc).reserved) _

theorem liveEq (ok : Represents v rows) (sz : rows.length = n.kind.toNat)
    (b : Bases) (hc : c < 8) : live v b c = column b n c := by
  rw [live, (ok c hc).size, sz, column]

theorem inside (ok : Represents v rows) (hc : c < 8) (hit : (live v b c).contains q) :
    (allocation v b c).contains q := ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (covers ok hc)⟩

theorem outside (ok : Represents v rows) (miss : ∀ j, j < 8 → ¬(allocation v b j).contains q)
    (m : Memory) : heap v b m q = m q := by
  suffices ∀ js : List Nat, (∀ j ∈ js, j < 8) → ∀ z : Memory,
      js.foldl (install v b) z q = z q from
    this (List.range 8) (fun _ h => List.mem_range.mp h) m
  intro js
  induction js with
  | nil => intros; rfl
  | cons j js ih =>
    intro small z
    have hj := small j List.mem_cons_self
    have no : ¬(live v b j).contains q := fun h => miss j hj (inside ok hj h)
    rw [List.foldl_cons, ih (fun k h => small k (List.mem_cons_of_mem _ h))]
    exact if_neg no

private theorem placed (ok : Represents v rows) (alloc : Allocated v b) (hc : c < 8)
    (hit : (live v b c).contains q) (js : List Nat) (small : ∀ j ∈ js, j < 8)
    (start : c ∈ js ∨ m q = (v c).bytes (q.toNat - (b c).toNat)) :
    js.foldl (install v b) m q = (v c).bytes (q.toNat - (b c).toNat) := by
  induction js generalizing m with
  | nil => exact start.resolve_left (by simp)
  | cons j js ih =>
    rw [List.foldl_cons]
    refine ih (fun k h => small k (List.mem_cons_of_mem _ h)) ?_
    by_cases eq : c = j
    · subst j
      exact .inr (if_pos hit)
    · have hj := small j List.mem_cons_self
      have sep := alloc.apart c hc j hj eq
      have no : ¬(live v b j).contains q :=
        fun h => away sep (inside ok hc hit) (inside ok hj h)
      have skip : install v b m j q = m q := if_neg no
      rw [skip]
      simpa only [List.mem_cons, eq, false_or] using start

theorem rowAddress (ok : Represents v rows) (hc : c < 8) {k i : Nat}
    (hk : k < rows.length) (hi : i < stride (wide c)) (b : Bases) :
    (b c).toNat + k * stride (wide c) + i < (live v b c).stop := by
  have step := Nat.mul_le_mul_right (stride (wide c)) hk
  rw [Nat.succ_mul] at step
  change _ < (b c).toNat + (v c).len * stride (wide c)
  rw [(ok c hc).size]
  omega

theorem backing (ok : Represents v rows) (sz : rows.length = n.kind.toNat)
    (alloc : Allocated v b) (m : Memory) : Backing (heap v b m) b n rows := by
  refine ⟨sz, ?_, alloc.aligned, ?_⟩
  · intro j hj
    rw [← liveEq ok sz b hj]
    exact Nat.lt_of_le_of_lt (covers ok hj) (alloc.fits j hj)
  intro k r found j hj i hi
  have addr := rowAddress ok hj (List.getElem?_eq_some_iff.mp found).choose hi b
  have bound := Nat.lt_of_lt_of_le addr (covers ok hj)
  have fits := alloc.fits j hj
  let pos := (b j).toNat + k * stride (wide j) + i
  let p := BitVec.ofNat 64 pos
  have exactPos : p.toNat = pos := Nat.mod_eq_of_lt (Nat.lt_trans bound fits)
  have hit : (live v b j).contains p := by
    unfold Region.contains
    rw [exactPos]
    exact ⟨by change (b j).toNat ≤ pos; unfold pos; omega, addr⟩
  have atByte := placed (m := m) ok alloc hj hit (List.range 8)
    (fun _ h => List.mem_range.mp h) (.inl (List.mem_range.mpr hj))
  rw [exactPos, show pos - (b j).toNat = k * stride (wide j) + i by unfold pos; omega] at atByte
  exact atByte.trans ((ok j hj).bytes k r found i hi)

#print axioms covers
#print axioms liveEq
#print axioms outside
#print axioms rowAddress
#print axioms backing
end NiuePay.A64.Deferred.Capture
