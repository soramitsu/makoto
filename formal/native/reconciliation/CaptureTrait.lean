import CaptureFrame

/-!
Stage the capture and the pair for the selected first timing arm.
The other two arms and the surrounding clocks are not executed here.
Rebased read-only method bytes live in a separate image address space.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Link where
  table : Word
  method : Word
  resume : Word

def contents (s table : Word) : Nat → Word
  | 0 | 1 => headers s
  | 2 => offset s 152
  | 3 => captured s
  | _ => table

def stage (s table : Word) (m : Memory) : Memory := fun q =>
  let k := q.toNat - (s.toNat + 472)
  if s.toNat + 472 ≤ q.toNat ∧ q.toNat < s.toNat + 512 then
    some (lane (contents s table (k/8)) (k%8))
  else m q

def methodBytes (table method : Word) : Memory := fun q =>
  let i := (q - offset table 40).toNat
  if i < 8 then some (lane method i) else none

/-- The BLR for the arm at index zero. The loaded table pointer selects
the method, and the loaded closure pointer supplies x0. -/
def dispatch (ro : Memory) (s lr : Word) (prior : Regs) (m : Memory) :
    Option (Word × Regs) := do
  let data ← read64 m (offset s 496)
  let table ← read64 m (offset s 504)
  let pc ← read64 ro (offset table 40)
  return (pc, registers prior s data lr)

variable {s table : Word} {m : Memory}

theorem staged (space : Space s) (table : Word) (m : Memory) (j : Nat) (hj : j < 5) :
    read64 (stage s table m) (offset s (472+8*j)) = some (contents s table j) := by
  apply littleEndian
  intro i hi
  have base := place space (k := 472 + 8*j) (by omega)
  have top := space.top
  have addr : (offset (offset s (472+8*j)) i).toNat = s.toNat + (472+8*j) + i := by
    rw [position (by omega), base]
  unfold stage
  simp only [addr, if_pos (by omega : s.toNat + 472 ≤ s.toNat + (472 + 8*j) + i ∧
    s.toNat + (472 + 8*j) + i < s.toNat + 512)]
  rw [show (s.toNat + (472 + 8*j) + i - (s.toNat + 472))/8 = j by omega,
      show (s.toNat + (472 + 8*j) + i - (s.toNat + 472))%8 = i by omega]

theorem mapped (table method : Word) :
    read64 (methodBytes table method) (offset table 40) = some method := by
  apply littleEndian
  intro i hi
  have back : offset (offset table 40) i - offset table 40 = BitVec.ofNat 64 i := by
    rw [offset, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [methodBytes, back, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos hi]

theorem entry (space : Space s) (l : Link) (slide : Word) (x : Regs) (m : Memory) :
    dispatch (methodBytes (slide + l.table) (slide + l.method))
      s (slide + l.resume) x (stage s (slide + l.table) m) =
        some (slide + l.method, incoming x s (slide + l.resume)) := by
  have data : read64 (stage s (slide + l.table) m) (offset s 496) = some (captured s) :=
    staged space _ _ 3 (by decide)
  have method : read64 (stage s (slide + l.table) m) (offset s 504) = some (slide + l.table) :=
    staged space _ _ 4 (by decide)
  simp only [dispatch, data, method, Option.bind_eq_bind, Option.bind_some, mapped]
  rfl

theorem keepHeader {b : Bases} {n : Lengths} (space : Space s) (table : Word)
    (h : ClosureMemory.Header m (headers s) b n) :
    ClosureMemory.Header (stage s table m) (headers s) b n := by
  have base : (headers s).toNat = s.toNat + 176 := place space (by decide)
  have top := space.top
  have kept : ∀ k, k < 192 → stage s table m (offset (headers s) k) = m (offset (headers s) k) := by
    intro k hk
    unfold stage
    rw [position (by omega), if_neg (by omega)]
  refine ⟨h.fit, h.aligned, ?_, ?_⟩
  · intro j hj i hi
    rw [kept _ (by omega)]
    exact h.data j hj i hi
  · intro j w eq i hi
    have hj : j < 8 := by
      by_cases ok : j < 8
      · exact ok
      · have ex : j = j-8+8 := by omega
        rw [ex] at eq
        contradiction
    rw [kept _ (by omega)]
    exact h.sizes j w eq i hi

#print axioms staged
#print axioms mapped
#print axioms entry
#print axioms keepHeader
end NiuePay.A64.Deferred.Capture
