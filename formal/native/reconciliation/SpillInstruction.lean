import SpillStep

/-!
Run record and private-frame traffic over a single byte memory. An
instruction may write the record, write the frame, or neither. The
separation precondition ensures that each bank retains its meaning.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch Bytes
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev Bank := Memory → CPU → (Nat → Word) → Op → Option Memory

/-- Read the adjusted column pointers from the incoming descriptors.
No row list, source column base, or slice start is an input. -/
def captured (m : Memory) (x : Call) (saved : Nat → Word) : Env :=
  let base := fun j => ((descriptor m x j).getD (0,0)).1
  ⟨x, ⟨base, [], 0, 0⟩, saved⟩

variable {e : Env} {m post mid : Memory} {n : Lengths} {cpu next : CPU}
  {op : Op} {row : Option Row} {pc : Nat}

private theorem wordEq (view : View m e.call e.slice) (v : Value) :
    word (captured m e.call e.saved) n v = word e n v := by
  cases v <;> try rfl
  case data j =>
    by_cases h : j < 8
    · rw [word, word, if_pos h, if_pos h]
      have zero (x : Word) : address x 0 j = x := by
        unfold address
        split
        · exact BitVec.add_zero _
        · rw [show (0 : Word) <<< 3 = 0 by rfl]
          exact BitVec.add_zero _
      change some (address ((descriptor m e.call j).getD (0,0)).1 0 j) = _
      rw [zero, descriptorEq view h]
      rfl
    · simp only [word, if_neg h]

/-- The captured memory is used only for the pointers. Loads and writes
on the private frame use the current memory, including prior iterations. -/
def bank (initial : Memory) (x : Call) (saved : Nat → Word) (n : Lengths) : Bank :=
  access (captured initial x saved) n

theorem capturedEq (view : View m e.call e.slice) (n : Lengths) :
    bank m e.call e.saved n = access e n := by
  funext now s noise instr
  unfold bank
  have same : ptr (captured m e.call e.saved) = ptr e := rfl
  have bytes : check (captured m e.call e.saved) n = check e n := by
    funext mem cpu k
    rw [check, check, same]
    cases read64 mem (ptr e k) <;> first | rfl | simp only [wordEq view]
  cases instr <;> first | rfl | simp only [access, write, bytes, wordEq view, same]

theorem chain (a : Writes m mid e.call) (b : Writes mid post e.call) :
    Writes m post e.call := by
  intro p h
  by_cases same : post p = mid p
  · exact a p (by rwa [same] at h)
  · exact b p same

theorem idle (x : Call) (mem : Memory) : Writes mem mem x := fun _ h => (h rfl).elim

private theorem holdRecord (view : View m e.call e.slice)
    (stable : Stores.Outside m mid e.call 0 96) (held : Holds e n m cpu) :
    Holds e n mid cpu := by
  intro k a h w hw
  have old := held k a h w hw
  have pos := location view (Nat.le_of_lt h)
  have room := view.stack.1
  have top := BitVec.isLt e.call.sp
  have sep := view.separate
  unfold Apart at sep
  have eq (i : Nat) (hi : i < 8) :
      mid (offset (ptr e k) i) = m (offset (ptr e k) i) :=
    stable _ (by rw [offsetExact (by omega)]; omega)
  unfold read64 at old ⊢
  rwa [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]

private theorem holdStack (view : View m e.call e.slice) (outside : Outside e m post)
    (h : Stores.Represents m e.call n cpu) : Stores.Represents post e.call n cpu := by
  intro k hk w hw i hi
  have bound := view.record.1
  have size := hk.2
  have sep := view.separate
  unfold Apart at sep
  have fits : (e.call.x 0).toNat + k + i < 2^64 := by omega
  rw [outside _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]; omega)]
  exact h k hk w hw i hi

def update (ops : Bank) (x : Call) (n : Lengths) (m : Memory)
    (s : CPU) (noise : Nat → Word) (op : Op) : Option Memory :=
  ops (Stores.emit m x n s noise op) s noise op

theorem updateEq (view : View m e.call e.slice) (rep : Holds e n m cpu)
    (record : Stores.Represents m e.call n cpu) (site : code pc = some op)
    (ok : transfer n row cpu op = some next) (unknown : Nat → Word) :
    ∃ now, update (access e n) e.call n m cpu unknown op = some now ∧
      Holds e n now next ∧ Stores.Represents now e.call n next ∧ Writes m now e.call := by
  let mid := Stores.emit m e.call n cpu unknown op
  obtain ⟨new, stable⟩ := StoreRun.instruction view.record record site ok unknown
  have writes : Writes m mid e.call := by
    intro q h
    have away := mt (stable q) h
    left
    omega
  have nextView := afterWrites view writes
  obtain ⟨post, act, held, outside⟩ :=
    instruction nextView (holdRecord view stable rep) site ok unknown
  refine ⟨post, act, held, holdStack nextView outside new, chain (e := e) writes ?_⟩
  intro p diff
  right
  have away := mt (outside p) diff
  omega

#print axioms capturedEq
#print axioms updateEq
end NiuePay.A64.Deferred.Spill
