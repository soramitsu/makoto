import Std

/-! PC-relative address equations for the measured Darwin code.
Use signed mathematical offsets before narrowing. A valid image fits
entirely in the 64-bit address space. Calls also need their return PC.
RET and BLR get their destination from a register, not a displacement. -/
namespace NiuePay.Relocated
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def limit : Int := 18446744073709551616
def extent : Int := 0x84000

structure Mapping where
  base : Int
  aligned : base % 4096 = 0
  lower : 0x100000000 ≤ base
  upper : base + extent ≤ limit

def signed (n bits : Nat) : Int :=
  if n < 2^(bits-1) then (n : Int) else (n : Int) - (2:Int)^bits

inductive Kind where
  | next | branch | call | conditional | page | ret | indirect
  deriving DecidableEq, BEq, Repr

def kind (w : Nat) : Kind :=
  if w / 2^26 = 5 then .branch
  else if w / 2^26 = 37 then .call
  else if w / 2^24 = 0x54 ∨ w / 2^24 % 128 = 0x34 ∨
          w / 2^24 % 128 = 0x35 ∨ w / 2^24 % 128 = 0x37 then .conditional
  else if w / 2^31 = 1 ∧ w / 2^24 % 32 = 16 then .page
  else if w = 0xd65f03c0 then .ret
  else if w = 0xd63f0120 then .indirect
  else .next

def displacement (w : Nat) : Int :=
  match kind w with
  | .branch | .call => 4 * signed (w % 2^26) 26
  | .conditional =>
      if w / 2^24 % 128 = 0x37 then 4 * signed (w / 32 % 2^14) 14
      else 4 * signed (w / 32 % 2^19) 19
  | .page => 4096 * signed (4 * (w / 32 % 2^19) + w / 2^29 % 4) 21
  | _ => 4

/-- For register transfers the relative address in this table is the
continuation. Its target is handled in `nextPC`. -/
def address (pc : Int) (w : Nat) : Int :=
  (if kind w = .page then pc - pc % 4096 else pc) + displacement w

def nextPC (pc : Int) (w : Nat) (taken : Bool) (reg : Int) :=
  match kind w with
  | .ret | .indirect => reg
  | .conditional => if taken then address pc w else pc + 4
  | .call | .branch => address pc w
  | .next | .page => pc + 4

def link (pc : Int) (w : Nat) (prior : Int) : Int :=
  if kind w = .call ∨ kind w = .indirect then pc + 4 else prior

theorem page (m : Mapping) (p : Int) :
    (m.base + p) % 4096 = p % 4096 := by
  rw [Int.add_emod, m.aligned, Int.zero_add, Int.emod_emod]

theorem move (m : Mapping) (p : Int) (w : Nat) :
    address (m.base+p) w = m.base + address p w := by
  unfold address
  rw [page]
  split <;> omega

theorem step (m : Mapping) (p r : Int) (w : Nat) (take : Bool) :
    nextPC (m.base+p) w take (m.base+r) = m.base + nextPC p w take r := by
  unfold nextPC
  cases kind w <;> cases take <;> simp [move, Int.add_assoc]

theorem returnAddress (m : Mapping) (p old : Int) (w : Nat) :
    link (m.base+p) w (m.base+old) = m.base + link p w old := by
  unfold link
  split <;> omega

theorem fits (m : Mapping) (i : Int) (lo : 0 ≤ i) (hi : i < extent) :
    0 ≤ m.base + i ∧ m.base + i < limit := by
  have := m.lower
  have := m.upper
  omega

theorem exactWord (m : Mapping) (i : Int) (lo : 0 ≤ i) (hi : i < extent) :
    (BitVec.ofInt 64 (m.base+i)).toNat = (m.base+i).toNat := by
  obtain ⟨a,b⟩ := fits m i lo hi
  rw [BitVec.toNat_ofInt]
  change ((m.base+i) % limit).toNat = _
  rw [Int.emod_eq_of_lt a b]

/-- A single naturally aligned relaxed LDADD on the eight-byte global.
Its input is the value at the read-modify-write event. No ordering of
other memory is inferred from this transition. -/
structure Event where
  before : BitVec 64
  after : BitVec 64
  returned : BitVec 64

def increment (v : BitVec 64) : Event := ⟨v, v+1, v⟩

def stopped (e : Event) : Bool := e.returned.getLsbD 63

theorem oldHighBit (v : BitVec 64) :
    stopped (increment v) = true ↔ 2^63 ≤ v.toNat := by
  simp only [stopped, increment, BitVec.getLsbD]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hv := v.isLt
  omega

theorem wrap (v : BitVec 64) :
    (increment v).after.toNat = (v.toNat + 1) % 2^64 := by
  simp [increment, BitVec.toNat_add]

def chain (v : BitVec 64) : Nat → BitVec 64
  | 0 => v
  | n+1 => (increment (chain v n)).after

/-- The order here is the modification order of increments of this
counter alone, with no intervening reset or other change. -/
theorem serial (v : BitVec 64) (n : Nat) :
    chain v n = v + BitVec.ofNat 64 n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, ih]
    simp [increment, BitVec.add_assoc, BitVec.ofNat_add]

structure Site where
  pc : Nat
  word : Nat
  tag : Kind
  target : Nat

def valid (read : Nat → Nat) (s : Site) : Prop :=
  read s.pc = s.word ∧ kind s.word = s.tag ∧
  address s.pc s.word = (s.target : Int) ∧
  s.pc % 4 = 0 ∧ 0x838 ≤ s.pc ∧ s.pc < 0x4a158 ∧
  s.target % 4 = 0 ∧ (s.target : Int) < extent

instance (read : Nat → Nat) (s : Site) : Decidable (valid read s) := by
  unfold valid
  infer_instance

/-- Fetch and continuation fit at every admitted base. The relative
address is an ADRP result, a direct target or the continuation. For
register transfers the supplied register still determines the PC. -/
theorem site (m : Mapping) (read : Nat → Nat) (s : Site) (h : valid read s)
    (take : Bool) (reg old : Int) :
    read s.pc = s.word ∧ kind s.word = s.tag ∧
    address (m.base+s.pc) s.word = m.base+s.target ∧
    (BitVec.ofInt 64 (m.base+s.pc)).toNat = (m.base+s.pc).toNat ∧
    (BitVec.ofInt 64 (m.base+(s.pc+4))).toNat = (m.base+(s.pc+4)).toNat ∧
    (BitVec.ofInt 64 (m.base+s.target)).toNat = (m.base+s.target).toNat ∧
    nextPC (m.base+s.pc) s.word take reg =
      m.base + nextPC s.pc s.word take (reg-m.base) ∧
    link (m.base+s.pc) s.word old = m.base + link s.pc s.word (old-m.base) := by
  obtain ⟨rd, tag, addr, _, _, last, _, bound⟩ := h
  refine ⟨rd, tag, by rw [move, addr], exactWord m _ ?_ ?_,
    exactWord m _ ?_ ?_, exactWord m _ ?_ bound, ?_, ?_⟩
  · omega
  · unfold extent; omega
  · omega
  · unfold extent; omega
  · omega
  · simpa only [show m.base + (reg-m.base) = reg by omega] using step m s.pc (reg-m.base) s.word take
  · simpa only [show m.base + (old-m.base) = old by omega] using returnAddress m s.pc (old-m.base) s.word

/-- Connect the word fields at the counter to the high-bit decision.
The instruction is the 64-bit relaxed form with Rs=10, Rn=Rt=9. -/
def counterPair (read : Nat → Nat) : Bool :=
  let a := read 0x214c8
  let b := read 0x214cc
  a / 2^21 == 0x7c1 && a / 2^16 % 32 == 10 && a / 2^10 % 64 == 0 &&
  a / 32 % 32 == 9 && a % 32 == 9 &&
  b / 2^24 == 0xb7 && b / 2^19 % 32 == 31 && b % 32 == 9 &&
  kind b == .conditional && address 0x214cc b == 0x21908

theorem dispatch (m : Mapping) (v : BitVec 64) :
    nextPC (m.base+0x214cc) 0xb7f821e9 (stopped (increment v)) 0 =
      m.base + (if 2^63 ≤ v.toNat then 0x21908 else 0x214d0) := by
  have tag : kind 0xb7f821e9 = .conditional := by decide
  have dst : address 0x214cc 0xb7f821e9 = 0x21908 := by decide
  simp only [nextPC, tag, move, dst, oldHighBit]
  split <;> simp [Int.add_assoc]

#print axioms site
#print axioms dispatch
#print axioms serial
#print axioms page
#print axioms move
#print axioms step
#print axioms returnAddress
#print axioms fits
#print axioms exactWord
#print axioms oldHighBit
#print axioms wrap
end NiuePay.Relocated
