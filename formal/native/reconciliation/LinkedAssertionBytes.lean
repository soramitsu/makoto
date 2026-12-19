import LinkedAssertion

/-! Materialize the four stores in comparison order. The handler sees
two aligned pairs. Neither store pair reaches the ledger, the saved
registers, the Rust result or the padding of the other pair. -/
namespace NiuePay.A64.Residual.Assertion
open NiuePay.Batch Bytes Driver
open CallerInput.A64.ClosureCalls (ResultPair)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private def write8 (m : Memory) (dst : Word) (v : Byte) : Memory :=
  fun q => if q.toNat = dst.toNat then some v else m q

def stores (a : Plan) (fp : Word) (m : Memory) (r : ResultPair) : Memory :=
  let m := Adapter.write64 m (fp - BitVec.ofNat 64 a.count) r.1
  let m := write8 m (fp - BitVec.ofNat 64 a.status) r.2
  let m := Adapter.write64 m (fp - BitVec.ofNat 64 a.required) a.expected
  write8 m (fp - BitVec.ofNat 64 a.zero) 0

/-- Take the count B.NE before the status test. Neither matching nor
missing input constitutes a transfer to the assertion handler. -/
def dispatch (words : List Nat) (i : Nat) (fp slide : Word) (m : Memory) (r : ResultPair) :
    Option (Entry × Memory) := do
  let a ← decode words i
  let written := stores a fp m r
  let pc ← if r.1 ≠ a.expected then some a.countFail
           else if r.2 ≠ 0 then some a.statusFail else none
  let point ← target words fp slide pc
  return (point, written)

def snapshot (base : Word) (m : Memory) (actual expected : ResultPair) : Memory :=
  let m := Adapter.write64 m (base + 96) actual.1
  let m := write8 m (base + 104) actual.2
  let m := Adapter.write64 m (base + 112) expected.1
  write8 m (base + 120) expected.2

theorem reaches (i : Nat) (hi : i < 16) (base slide : Word) (m : Memory) (r : ResultPair) :
    dispatch Mach.closureWords i (base+160) slide m r =
      if r = (width i, 0) then none else
        some (entry base slide, snapshot base m r (width i, 0)) := by
  have saved : stores (checked i) (base+160) m r = snapshot base m r (width i,0) := by
    simp only [stores, checked, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [dispatch, decoded i hi]
  simp only [Option.bind_eq_bind, Option.bind_some, saved]
  obtain ⟨used,code⟩ := r
  simp only [checked, Prod.mk.injEq]
  by_cases count : used = width i
  · by_cases status : code = 0
    · simp [count, status]
    · simp [count, show code ≠ 0#8 from status]
      rw [show target Mach.closureWords (base+160#64) slide 278 = _ from branch base slide]; rfl
  · simp [count]
    rw [show target Mach.closureWords (base+160#64) slide 278 = _ from branch base slide]; rfl

def read (m : Memory) (ptr : Word) : Option ResultPair := do
  let count ← Adapter.read64 m ptr
  let status ← m (ptr + 8)
  return (count,status)

-- A byte outside these two half-open intervals retains its pre-call
-- value, including each pair's seven padding bytes.
def outside (base q : Word) :=
  q.toNat < base.toNat + 96 ∨
  (base.toNat + 105 ≤ q.toNat ∧ q.toNat < base.toNat + 112) ∨
  base.toNat + 121 ≤ q.toNat

variable {base : Word} {m : Memory} {actual expected : ResultPair}

private theorem atOffset (fit : base.toNat + 176 ≤ 2^64) {j : Nat} (small : j < 176) :
    (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega)]

private theorem atByte (fit : base.toNat + 176 ≤ 2^64) {j k : Nat} (small : j < 128)
    (tiny : k < 9) : (Adapter.offset (base + BitVec.ofNat 64 j) k).toNat = base.toNat + j + k := by
  rw [Adapter.offset, BitVec.toNat_add, atOffset fit (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]

private theorem bytes (fit : base.toNat + 176 ≤ 2^64) (q : Word) :
    snapshot base m actual expected q =
    (if q.toNat = base.toNat + 120 then some expected.2 else
     if base.toNat + 112 ≤ q.toNat ∧ q.toNat < base.toNat + 120 then
       some (lane expected.1 (q.toNat - (base.toNat + 112))) else
     if q.toNat = base.toNat + 104 then some actual.2 else
     if base.toNat + 96 ≤ q.toNat ∧ q.toNat < base.toNat + 104 then
       some (lane actual.1 (q.toNat - (base.toNat + 96))) else m q) := by
  unfold snapshot write8 Adapter.write64
  erw [atOffset fit (show 120 < 176 by decide), atOffset fit (show 112 < 176 by decide),
      atOffset fit (show 104 < 176 by decide), atOffset fit (show 96 < 176 by decide)]

theorem unchanged (fit : base.toNat + 176 ≤ 2^64) (q : Word) (away : outside base q) :
    snapshot base m actual expected q = m q := by
  unfold outside at away
  rw [bytes fit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem arguments (fit : base.toNat + 176 ≤ 2^64) :
    let after := snapshot base m actual expected
    read after (base+96) = some actual ∧ read after (base+112) = some expected := by
  intro after
  have used : Adapter.read64 after (base+96) = some actual.1 := by
    apply littleEndian
    intro i hi
    unfold after
    erw [bytes fit, atByte (k := i) fit (show 96 < 128 by decide) (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have code : after (base + 96 + 8) = some actual.2 := by
    unfold after
    erw [bytes fit, BitVec.add_assoc, show (96 + 8 : Word) = 104 by rfl,
      atOffset fit (show 104 < 176 by decide), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have need : Adapter.read64 after (base+112) = some expected.1 := by
    apply littleEndian
    intro i hi
    unfold after
    erw [bytes fit, atByte (k := i) fit (show 112 < 128 by decide) (by omega), if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  have status : after (base + 112 + 8) = some expected.2 := by
    unfold after
    erw [bytes fit, BitVec.add_assoc, show (112 + 8 : Word) = 120 by rfl,
      atOffset fit (show 120 < 176 by decide), if_pos rfl]
  simp only [read, used, code, need, status, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨trivial,trivial⟩

theorem ledger {t : Totals} (fit : base.toNat + 176 ≤ 2^64) (kept : Stores.RecordAt m base t) :
    Stores.RecordAt (snapshot base m actual expected) base t := by
  refine ⟨kept.fit, kept.aligned, ?_⟩
  intro j k hj hk
  rw [unchanged fit, kept.bytes j k hj hk]
  left
  unfold Stores.address Stores.slotAddress
  rw [BitVec.toNat_add, atOffset fit (by omega : 8*j < 176), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms reaches
#print axioms unchanged
#print axioms arguments
#print axioms ledger
end NiuePay.A64.Residual.Assertion
