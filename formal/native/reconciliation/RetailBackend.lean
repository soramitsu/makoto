import RetailBytes
import RetailDelta

/-! Concrete instruction backend. Memory, fetch, register writes and
publication permissions operate only on local arrays and integers. -/
namespace NiuePay.RetailBackend
open RetailDecode RetailBytes RetailDelta
set_option autoImplicit false

structure State where
  pc : Nat
  regs : Array Nat
  regions : Image
  deriving Inhabited

def values (b : Array Nat) : Registers := fun i => b[i]?.getD 0

def word (s : State) : Option Nat := do
  let pc := BitVec.ofNat 64 s.pc
  let a ← readByte s.regions pc.toNat
  let b ← readByte s.regions (pc+1).toNat
  let c ← readByte s.regions (pc+2).toNat
  let d ← readByte s.regions (pc+3).toNat
  return a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat

def decode (s : State) (w : Nat) : Option Effect :=
  execute (values s.regs) (load s.regions) s.pc w

def safe (idx : Nat) (e : Request) : Bool :=
  decide (2^32 ≤ e.address ∧ e.address < 2^34 ∧
    (e.writing = true → (0x30ffff000 ≤ e.address ∧ e.address < 0x310000000) ∨
      (20069945 ≤ idx ∧ 0x330000fa0 ≤ e.address ∧ e.address < 0x330001000)))

def permitted (s : State) (idx : Nat) (e : Effect) : Bool :=
  decide (2^32 ≤ s.pc ∧ s.pc + 4 ≤ 5*2^30 ∧ s.pc % 4 = 0) &&
    (requests e.data).all (safe idx)

def width (i : Nat) := if i < 32 then 64 else if i == 32 then 4 else 128
def bounded (p : Nat × Nat) := decide (p.1 < 65 ∧ p.2 < 2^width p.1)

def commit (s : State) (e : Effect) (m : Image) : State :=
  ⟨e.next,applyBank s.regs e.writes,m⟩

/-- Advance without using any observation, including the proposed next PC. -/
def advance (s : State) (idx : Nat) : Option (Nat × Effect × State) := do
  let w ← word s
  let e ← decode s w
  if e.next < 2^64 ∧ e.writes.all bounded ∧ permitted s idx e then
    let m ← perform s.regions e.data
    return (w,e,commit s e m)
  else none

end NiuePay.RetailBackend
