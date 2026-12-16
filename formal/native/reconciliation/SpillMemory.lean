import DeferredOutput

/-!
Physical bytes for the 144-byte private batch frame. At the two cuts
only live tagged words constrain the bytes. All writes are retained,
including writes to slots no longer live. The word at offset 144 is
the incoming eighth descriptor pointer, outside the private frame.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch Bytes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Env where
  call : Bytes.Call
  slice : Bytes.Slice
  saved : Nat → Word

def word (e : Env) (n : Lengths) : Value → Option Word
  | .unknown => none
  | .saved r => some (e.saved r)
  | .totals => some (e.call.x 0)
  | .desc j => some (descriptorAddr e.call j)
  | .data j => some (if j < 8 then e.slice.adjusted j else 0)
  | .len j => some ((scalar n (.len j)).getD 0)
  | v => scalar n v

theorem scalarWord {n : Lengths} {v : Value} {w : Word} (e : Env)
    (h : scalar n v = some w) : word e n v = some w := by
  cases v <;> first | contradiction | exact h | skip
  rw [word, h]
  rfl

def ptr (e : Env) (k : Nat) : Word := offset (e.call.sp - 144) k

def Holds (e : Env) (n : Lengths) (m : Memory) (s : CPU) : Prop :=
  ∀ k, k % 8 = 0 → k < 144 → ∀ w, word e n (s.stack k) = some w →
    read64 m (ptr e k) = some w

def Outside (e : Env) (m now : Memory) : Prop :=
  ∀ q, q.toNat < e.call.sp.toNat - 144 ∨ e.call.sp.toNat ≤ q.toNat → now q = m q

theorem Outside.refl (e : Env) (m : Memory) : Outside e m m := fun _ _ => rfl

variable {e : Env} {m mid now : Memory} {n : Lengths} {s : CPU} {k : Nat}

theorem Outside.trans (first : Outside e m mid) (second : Outside e mid now) :
    Outside e m now := fun q h => (second q h).trans (first q h)

theorem Outside.view (outside : Outside e m now) (v : View m e.call e.slice) :
    View now e.call e.slice := by
  apply afterWrites v
  intro q diff
  right
  have h := mt (outside q) diff
  omega

def write (e : Env) (n : Lengths) (m : Memory) (k : Nat) (v : Value) (unknown : Word) :=
  Stores.write m (ptr e k) ((word e n v).getD unknown)

def check (e : Env) (n : Lengths) (m : Memory) (s : CPU) (k : Nat) : Bool :=
  match read64 m (ptr e k) with
  | none => false
  | some w => word e n (if k == 144 then .desc 7 else s.stack k) == some w

theorem location (view : View m e.call e.slice) (h : k ≤ 144) :
    (ptr e k).toNat = e.call.sp.toNat - 144 + k := by
  have room := view.stack.1
  have base : (e.call.sp - 144).toNat = e.call.sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (show (144 : Word) ≤ e.call.sp from BitVec.le_def.mpr room)]
    rfl
  have limit := BitVec.isLt e.call.sp
  rw [ptr, offsetExact (by omega), base]

theorem checked (view : View m e.call e.slice) (rep : Holds e n m s)
    (a : k % 8 = 0) (h : k = 144 ∨ k < 144 ∧ s.stack k ≠ .unknown) :
    check e n m s k = true := by
  rcases h with rfl | ⟨lt, valid⟩
  · have top := view.stack.2.1
    have arg : ptr e 144 = e.call.sp := by
      apply BitVec.eq_of_toNat_eq
      rw [location view (by decide), Nat.sub_add_cancel view.stack.1]
    rw [check, arg, view.flags.read rfl (by omega)]
    simp [word]
  · have known : ∃ w, word e n (s.stack k) = some w := by
      cases t : s.stack k <;> first | exact (valid t).elim | exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := known
    rw [check, rep k a lt w hw]
    simp [show k ≠ 144 by omega, hw]

theorem stored (view : View m e.call e.slice) (rep : Holds e n m s)
    (a : k % 8 = 0) (h : k < 144) (v : Value) (unknown : Word) :
    let now := write e n m k v unknown
    Holds e n now {s with stack := fun j => if j == k then v else s.stack j} ∧
      Outside e m now := by
  have room := view.stack.1
  have bound := BitVec.isLt e.call.sp
  have pos := location view (Nat.le_of_lt h)
  have fit : (ptr e k).toNat + 8 ≤ e.call.sp.toNat := by omega
  constructor
  · intro j aj hj w read
    simp only [beq_iff_eq] at read
    have here := location view (Nat.le_of_lt hj)
    have addr (i : Nat) (hi : i < 8) :
        (offset (ptr e j) i).toNat = (ptr e j).toNat + i := offsetExact (by omega)
    by_cases same : j = k
    · subst j
      simp only [if_true] at read
      apply littleEndian
      intro i hi
      simp only [write, Stores.write, addr i hi, read, Option.getD_some]
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg same] at read
      have equal (i : Nat) (hi : i < 8) :
          write e n m k v unknown (offset (ptr e j) i) = m (offset (ptr e j) i) := by
        rw [write, Stores.write, if_pos (by rw [addr i hi]; omega)]
      have old := rep j aj hj w read
      unfold read64 at old ⊢
      rwa [equal 0 (by decide), equal 1 (by decide), equal 2 (by decide), equal 3 (by decide),
        equal 4 (by decide), equal 5 (by decide), equal 6 (by decide), equal 7 (by decide)]
  · intro q away
    rw [write, Stores.write, if_pos (by omega)]

#print axioms scalarWord
#print axioms Outside.view
#print axioms location
#print axioms checked
#print axioms stored
end NiuePay.A64.Deferred.Spill
