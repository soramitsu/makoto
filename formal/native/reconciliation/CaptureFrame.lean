import CaptureHeader

/-!
Relevant portion of the measured driver's stack. The first 480 bytes
below SP are reserved for the closure and its callees. Above SP the
header starts at +176, the capture at +472, the first trait pair at
+496 and the tuple result at +1008. All four addresses are derived.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def arena (s : Word) : Region := ⟨s-480, 1584⟩
def headers (s : Word) := offset s 176
def captured (s : Word) := offset s 472
def destination (s : Word) := offset s 1008
def extent (b : Bases) (c : Nat) : Region := ⟨b c, 1048576 * stride (wide c)⟩

structure Space (s : Word) : Prop where
  room : 480 ≤ s.toNat
  top : s.toNat + 1104 ≤ 2^64
  aligned : s.toNat % 16 = 0

structure Layout (s : Word) (b : Bases) : Prop extends Space s where
  fits : ∀ c, c < 8 → (extent b c).stop < 2^64
  align : ∀ c, c < 8 → (b c).toNat % stride (wide c) = 0
  distinct : ∀ c, c < 8 → ∀ d, d < 8 → c ≠ d → (extent b c).separate (extent b d)
  stack : ∀ c, c < 8 → (extent b c).separate (arena s)

def registers (prior : Regs) (s closure lr : Word) : Regs := fun r =>
  match r with
  | 0 => closure
  | 8 => destination s
  | 30 => lr
  | 31 => s
  | r => prior r

def incoming (prior : Regs) (s lr : Word) := registers prior s (captured s) lr

variable {s : Word} {b : Bases} {v : Vectors} {c : Nat}

theorem below (space : Space s) :
    (s-480).toNat + 480 = s.toNat ∧ (arena s).stop = s.toNat + 1104 := by
  have h : (480 : Word) ≤ s := BitVec.le_def.mpr space.room
  have := space.room
  change _ ∧ (s-480).toNat + 1584 = _
  rw [BitVec.toNat_sub_of_le h]
  change s.toNat - 480 + 480 = _ ∧ s.toNat - 480 + 1584 = _
  omega

theorem place (space : Space s) {k : Nat} (h : k < 1104) :
    (offset s k).toNat = s.toNat + k := by
  have := space.top
  exact position (by omega)

theorem frames (space : Space s) (x : Regs) (lr : Word) : Frame (incoming x s lr) := by
  have lo := space.room
  have hi := space.top
  have alg := space.aligned
  have st : (s - 176).toNat = s.toNat - 176 :=
    BitVec.toNat_sub_of_le (show (176 : Word) ≤ s from
      BitVec.le_def.mpr (show 176 ≤ s.toNat by omega))
  have a : (captured s).toNat = s.toNat + 472 := place space (by decide)
  have b : (destination s).toNat = s.toNat + 1008 := place space (by decide)
  have areaEnd : (area (incoming x s lr)).stop = s.toNat := by
    change (s-176).toNat + 176 = _
    omega
  refine ⟨show 176 ≤ s.toNat by omega, alg, ?_, ?_, Or.inl ?_, ?_, Or.inl ?_⟩
  · change (captured s).toNat + 8 ≤ _
    omega
  · change (captured s).toNat % 8 = 0
    omega
  · change _ ≤ (captured s).toNat
    omega
  · change RecordMemory.Valid (destination s)
    constructor <;> omega
  · change _ ≤ (destination s).toNat
    omega

def Exact (v : Vectors) := ∀ j, j < 8 → (v j).cap = 1048576

theorem actualSize (size : Exact v) (b : Bases) (hc : c < 8) :
    allocation v b c = extent b c := by
  rw [allocation, size c hc, extent]

theorem reserved (l : Layout s b) (size : Exact v) : Allocated v b := by
  refine ⟨?_, l.align, ?_⟩
  · intro j hj
    rw [actualSize size b hj]
    exact l.fits j hj
  · intro j hj d hd ne
    rw [actualSize size b hj, actualSize size b hd]
    exact l.distinct j hj d hd ne

theorem separation (l : Layout s b) (hc : c < 8) :
    (column b (sliceLengths 1000000) c).separate (arena s) := by
  have less : (column b (sliceLengths 1000000) c).stop ≤ (extent b c).stop := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (stride (wide c))
      (by decide : 1000000 ≤ 1048576)) _
  rcases l.stack c hc with hi | lo
  · exact Or.inl (Nat.le_trans less hi)
  · exact Or.inr lo

theorem privateSpace (l : Layout s b) (x : Regs) (lr : Word) :
    View480.Private (incoming x s lr) (headers s) b (sliceLengths 1000000) := by
  obtain ⟨base,top⟩ := below l.toSpace
  have endAt : (View480.space (incoming x s lr)).stop = s.toNat := base
  refine ⟨frames l.toSpace x lr, l.room, .inr ?_, ?_⟩
  · change _ ≤ (offset s 176).toNat
    rw [place l.toSpace (by decide)]
    omega
  · intro j hj
    rcases separation l hj with hi | lo
    · exact .inl hi
    · exact .inr (Nat.le_trans (show (View480.space (incoming x s lr)).stop ≤
        (arena s).stop by omega) lo)

#print axioms below
#print axioms frames
#print axioms actualSize
#print axioms reserved
#print axioms separation
#print axioms privateSpace
end NiuePay.A64.Deferred.Capture
