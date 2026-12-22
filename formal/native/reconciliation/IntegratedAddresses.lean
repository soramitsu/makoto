import IntegratedStore

/-! Index arithmetic for the ordered flat-memory interpretation. Addresses
    wrap modulo 2^64. The logical region of a main stage starts at offset
    zero and has no residual bytes. -/
namespace NiuePay.IntegratedAddresses
open IntegratedCursor IntegratedStage IntegratedMemory IntegratedStore
set_option autoImplicit false
set_option maxHeartbeats 8000000

def plus (a : Addr) (n : Nat) := a + word n

theorem plus0 (a : Addr) : plus a 0 = a := by
  change a + 0 = a
  simp

theorem plus_add (a : Addr) (i j : Nat) : plus (plus a i) j = plus a (i+j) := by
  rw [plus,plus,plus,BitVec.add_assoc]
  simp only [word,BitVec.ofNat_add]

theorem dist (a : Addr) (i : Nat) (lt : i < 2^64) : (plus a i - a).toNat = i := by
  rw [plus,BitVec.add_comm,BitVec.add_sub_cancel,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem distinct (a : Addr) (i j : Nat) (li : i < 2^64) (lj : j < 2^64)
    (neq : i ≠ j) : plus a i ≠ plus a j := by
  intro same
  have h := dist a i li
  rw [same,dist _ _ lj] at h
  exact neq h.symm

def Outside (a : Addr) (n : Nat) (x : Addr) := ∀ i < n, plus a i ≠ x

theorem outside (a : Addr) (n : Nat) (x : Addr) (h : Outside a n x) :
    n ≤ (x-a).toNat := by
  apply Classical.byContradiction
  intro bad
  apply h (x-a).toNat (by omega)
  rw [plus,word,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

def first (p : Plan) (n : Nat) := if backwards p then n * stride p else 0
def rest (p : Plan) := if backwards p then 0 else stride p

theorem first_point (p : Plan) (s : Span) (n : Nat) (zero : s.residual = 0) (a : Addr) :
    point p s n a = plus a (first p n) := by
  simp only [point,first,size,zero,Nat.zero_add]
  split
  · rfl
  · exact (plus0 a).symm

theorem rest_point (p : Plan) (s : Span) :
    (after p s).dst = plus s.dst (rest p) ∧
    (copy p.kind = true → (after p s).src = plus s.src (rest p)) := by
  unfold after rest
  split
  · simp [plus0]
  · simp +contextual [plus]

theorem first_le (p : Plan) (n i : Nat) (lt : i < stride p) :
    first p n + i < (n+1)*stride p := by
  rw [Nat.succ_mul]
  unfold first
  split <;> omega

theorem rest_le (p : Plan) (n i : Nat) (lt : i < n * stride p) :
    rest p + i < (n+1)*stride p := by
  rw [Nat.succ_mul]
  unfold rest
  split <;> omega

def Earlier (p : Plan) (i j : Nat) := if backwards p then i > j else i < j

theorem order (p : Plan) (n i j : Nat) (a : i < stride p) (b : j < n*stride p) :
    Earlier p (first p n+i) (rest p+j) := by
  unfold Earlier first rest
  split <;> omega

theorem disjoint (p : Plan) (n i j : Nat) (a : i < stride p) (b : j < n*stride p) :
    first p n+i ≠ rest p+j := by
  have h := order p n i j a b
  unfold Earlier at h
  split at h <;> omega

theorem partition (p : Plan) (n i : Nat) (lt : i < (n+1)*stride p) :
    (∃ j < stride p, i = first p n + j) ∨
    (∃ j < n*stride p, i = rest p + j) := by
  rw [Nat.succ_mul] at lt
  unfold first rest
  split
  · by_cases k : i < n * stride p
    · exact .inr ⟨i,k,by omega⟩
    · exact .inl ⟨i-n*stride p,by omega,by omega⟩
  · by_cases k : i < stride p
    · exact .inl ⟨i,k,by omega⟩
    · exact .inr ⟨i-stride p,by omega,by omega⟩

/-- No byte already written may alias a source byte still to be read.
    CPYF uses the forward recurrence even when this condition fails. -/
def Ordered (p : Plan) (s : Span) (n : Nat) : Prop :=
  copy p.kind = true → ∀ i < n*stride p, ∀ j < n*stride p, Earlier p i j →
    plus s.dst i ≠ plus s.src j

theorem tail_order (p : Plan) (s : Span) (n : Nat) (o : Ordered p s (n+1)) :
    Ordered p (after p s) n := by
  intro copy i hi j hj before
  rw [(rest_point p s).1,(rest_point p s).2 copy,plus_add,plus_add]
  apply o copy _ (rest_le p n i hi) _ (rest_le p n j hj)
  unfold Earlier at *
  split at before <;> split <;> first | contradiction | omega

#print axioms plus_add
#print axioms dist
#print axioms outside
#print axioms first_point
#print axioms rest_point
#print axioms disjoint
#print axioms partition
#print axioms tail_order
end NiuePay.IntegratedAddresses
