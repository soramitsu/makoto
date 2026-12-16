import CaptureTrait
import CaptureCapacity
import SpillVerdict

/-!
The receipt array and the successful allocation addresses suffice to
build the closure's input. No capture word, vector header, packed data
or row list is an argument of the executable handoff.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def preparedMemory (ops : List Move) (v : Vectors) (m : Memory)
    (s : Word) (b : Bases) (table : Word) : Memory :=
  stage s table (copyBytes ops v b (heap v b m) (headers s))

def prepare (writes : List Store) (ops : List Move) (m : Memory) (p s : Word)
    (b : Bases) (table : Word) (count : Word) : Option Memory := do
  let v ← construct writes m p count
  return preparedMemory ops v m s b table

variable {s p table : Word} {b : Bases} {v : Vectors}
  {m : Memory} {rows : List Row} {q : Word} {rs : List Receipt}

theorem stackOnly (space : Space s) (out : ¬(arena s).contains q)
    (ops : List Move) (v : Vectors) (m : Memory) (b : Bases) (table : Word) :
    preparedMemory ops v m s b table q = heap v b m q := by
  have base : (headers s).toNat = s.toNat + 176 := place space (by decide)
  obtain ⟨lo,top⟩ := below space
  have span : ¬((s-480).toNat ≤ q.toNat ∧ q.toNat < (arena s).stop) := out
  have miss : ¬(ClosureMemory.vectorArea (headers s)).contains q := by
    change ¬((headers s).toNat ≤ q.toNat ∧ q.toNat < (headers s).toNat + 192)
    omega
  unfold preparedMemory stage
  rw [if_neg (by omega), untouched _ _ _ _ miss]

theorem unchanged (space : Space s) (out : ¬(arena s).contains q)
    (miss : ∀ c, c < 8 → ¬(extent b c).contains q)
    (packed : Represents v rows) (exactSize : Exact v) (m : Memory) (table : Word) :
    preparedMemory moves v m s b table q = m q := by
  rw [stackOnly space out]
  apply outside packed
  intro j hj
  rw [actualSize exactSize b hj]
  exact miss j hj

theorem preserved (l : Layout s b) (packed : Represents v rows) (size : rows.length = 1000000)
    (exactSize : Exact v) (m : Memory) (table : Word) :
    Backing (preparedMemory moves v m s b table) b (sliceLengths 1000000) rows := by
  have alloc := reserved l exactSize
  have source := backing (n := sliceLengths 1000000) packed size alloc m
  refine ⟨source.size,source.fits,source.aligned,?_⟩
  intro k r found j hj i hi
  have bound := rowAddress packed hj (List.getElem?_eq_some_iff.mp found).choose hi b
  rw [liveEq (n := sliceLengths 1000000) packed size b hj] at bound
  have fits := source.fits j hj
  let addr := BitVec.ofNat 64 ((b j).toNat + k * stride (wide j) + i)
  have hit : (column b (sliceLengths 1000000) j).contains addr := by
    unfold Region.contains addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans bound fits)]
    exact ⟨by change (b j).toNat ≤ _; omega, bound⟩
  rw [stackOnly l.toSpace (away (separation l hj) hit)]
  exact source.initialized k r found j hj i hi

theorem assembled (l : Layout s b) (packed : Represents v rows) (size : rows.length = 1000000)
    (exactSize : Exact v) (m : Memory) (table : Word) (x : Regs) (lr : Word) :
    Physical.Verdict.Input (incoming x s lr) (headers s) b
      (preparedMemory moves v m s b table) rows := by
  have base : (headers s).toNat = s.toNat + 176 := place l.toSpace (by decide)
  have top := l.top
  have aligned := l.aligned
  have hdr := header (n := sliceLengths 1000000) (addr := headers s) packed size
    (by omega) (by omega) (heap v b m) b
  exact ⟨privateSpace l x lr,
    staged l.toSpace table (copyBytes moves v b (heap v b m) (headers s)) 0 (by decide),
    keepHeader l.toSpace table hdr, preserved l packed size exactSize m table⟩

theorem input (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (link : Link) (slide : Word) :
    ∃ post, prepare stores moves m p s b (slide+link.table) 1000000 = some post ∧
      dispatch (methodBytes (slide+link.table) (slide+link.method))
        s (slide+link.resume) x post = some (slide+link.method, incoming x s (slide+link.resume)) ∧
      Physical.Verdict.Input (incoming x s (slide+link.resume)) (headers s) b post (rs.map project) ∧
      ∀ q, ¬(arena s).contains q → (∀ c, c < 8 → ¬(extent b c).contains q) → post q = m q := by
  obtain ⟨vs,run,packed⟩ := columns src size
  have count : (rs.map project).length = 1000000 := by rw [List.length_map, size]
  have caps : Exact vs := millionCap run packed count
  let start := copyBytes moves vs b (heap vs b m) (headers s)
  refine ⟨stage s (slide+link.table) start, ?_, entry l.toSpace link slide x start,
    assembled l packed count caps m _ x _, fun _ out miss =>
      unchanged l.toSpace out miss packed caps m _⟩
  rw [prepare,run]
  rfl

#print axioms stackOnly
#print axioms unchanged
#print axioms preserved
#print axioms assembled
#print axioms input
end NiuePay.A64.Deferred.Capture
