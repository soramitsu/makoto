import ColumnMemory

/-!
The successful Rust vector operations in the measured columns loop.
Buffers have relative byte addresses. Growth may move the storage.
Only the old initialized prefix is copied, and no uninitialized byte
is used to compute a row. Allocation success is an explicit boundary.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Buffer where
  len : Nat
  cap : Nat
  bytes : Nat → Option Byte

abbrev Vectors := Nat → Buffer
abbrev Store := Nat × Bool

def empty : Vectors := fun _ => ⟨0, 0, fun _ => none⟩

def minimum (w : Bool) : Nat := if w then 4 else 8

def reserve (w : Bool) (v : Buffer) : Buffer :=
  if v.len = v.cap then
    ⟨v.len, max (minimum w) (2*v.cap),
      fun k => if k < v.len * stride w then v.bytes k else none⟩
  else v

def push (r : Row) (c : Nat) (w : Bool) (v : Buffer) : Buffer :=
  let space := reserve w v
  let start := v.len * stride w
  ⟨v.len+1, space.cap, fun k =>
    if start ≤ k ∧ k < start + stride w then some (rowByte r c (k-start))
    else space.bytes k⟩

def put (r : Row) (v : Vectors) (op : Store) : Vectors := fun c =>
  if c = op.1 then push r c op.2 (v c) else v c

def stores : List Store := [(0,false),(1,true),(2,true),(3,true),
                            (4,true),(5,true),(6,true),(7,false)]

def append (ops : List Store) (v : Vectors) (r : Row) := ops.foldl (put r) v

theorem each (v : Vectors) (r : Row) (c : Nat) (h : c < 8) :
    append stores v r c = push r c (wide c) (v c) := by
  have cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

structure Packed (c : Nat) (v : Buffer) (rows : List Row) : Prop where
  size : v.len = rows.length
  reserved : v.len ≤ v.cap
  ceiling : v.cap ≤ max 8 (2*v.len)
  bytes : ∀ k r, rows[k]? = some r → ∀ i, i < stride (wide c) →
    v.bytes (k * stride (wide c) + i) = some (rowByte r c i)

def Represents (v : Vectors) (rows : List Row) : Prop :=
  ∀ c, c < 8 → Packed c (v c) rows

variable {c : Nat} {v : Buffer} {rows : List Row}

theorem room (ok : Packed c v rows) (w : Bool) :
    v.len < (reserve w v).cap ∧ (reserve w v).cap ≤ max 8 (2*(v.len+1)) := by
  have := ok.reserved
  have := ok.ceiling
  unfold reserve
  split
  · change v.len < max (minimum w) (2*v.cap) ∧ max (minimum w) (2*v.cap) ≤ _
    cases w <;> simp only [minimum, Bool.false_eq_true, if_false, if_true] <;> omega
  · omega

private theorem previous (w : Bool) (k : Nat) (lt : k < v.len * stride w) :
    (reserve w v).bytes k = v.bytes k := by
  simp only [reserve]
  split <;> simp [lt]

theorem pushed (ok : Packed c v rows) (r : Row) :
    Packed c (push r c (wide c) v) (rows ++ [r]) := by
  obtain ⟨enough, cap⟩ := room ok (wide c)
  refine ⟨by simp [push, ok.size], enough, cap, ?_⟩
  intro k t found i hi
  by_cases before : k < rows.length
  · rw [List.getElem?_append_left before] at found
    have lt : k * stride (wide c) + i < v.len * stride (wide c) := by
      rw [ok.size]
      have step := Nat.mul_le_mul_right (stride (wide c)) before
      rw [Nat.succ_mul] at step
      omega
    simp only [push, if_neg (show ¬(v.len * stride (wide c) ≤ k * stride (wide c) + i ∧
        k * stride (wide c) + i < v.len * stride (wide c) + stride (wide c)) by omega)]
    exact (previous _ _ lt).trans (ok.bytes k t found i hi)
  · have lt : k < (rows ++ [r]).length := by
      exact (List.getElem?_eq_some_iff.mp found).choose
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    have eq : k = rows.length := by omega
    subst k
    rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero] at found
    cases Option.some.inj found
    simp [push, ok.size, hi]

theorem advanced {vs : Vectors} (ok : Represents vs rows) (r : Row) :
    Represents (append stores vs r) (rows ++ [r]) := by
  intro j hj
  rw [each vs r j hj]
  exact pushed (ok j hj) r

theorem initial : Represents empty [] := by
  intro j _
  refine ⟨rfl, Nat.le_refl _, Nat.zero_le _, ?_⟩
  intro k r impossible
  simp at impossible

theorem bounded (ok : Packed c v rows) (h : rows.length ≤ 1000000) :
    v.len < 2^64 ∧ v.cap * stride (wide c) < 2^64 ∧ 2 * v.cap < 2^64 := by
  have := ok.size
  have := ok.ceiling
  unfold stride
  split <;> omega

#print axioms each
#print axioms room
#print axioms pushed
#print axioms advanced
#print axioms initial
#print axioms bounded
end NiuePay.A64.Deferred.Capture
