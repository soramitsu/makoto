import CounterTrace

/-! Symbolic execution from the measured assertion entry through the private
panic frames. PCs are offsets in the linked image. Stack and image pointers
are mathematical addresses under the layout contract of the executable.
Entry SP points to the caller frame, which the interpreter may not read.
The first shared access starts a separate trace in CounterTrace. -/
namespace NiuePay.HandlerTrace
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

inductive Value where
  | stack (offset : Int)
  | image (offset : Int)
  | literal (v : Nat)
  | input (reg : Nat)
  deriving DecidableEq

def eval (base sp : Int) (r : CounterTrace.Regs) : Value → Int
  | .stack i => sp + i
  | .image i => base + i
  | .literal i => i
  | .input i => r i

/-- Each private slot starts at an eight-byte boundary. A narrow store
initializes the low two bytes only. A subsequent whole word load from
such a slot is rejected. No older slot contents can be read through it. -/
inductive Slot where
  | word (x : Value)
  | half (x : Nat)

structure State where
  pc : Nat
  sp : Int
  reg : Nat → Value
  mem : Int → Option Slot

def put (s : State) (d : Nat) (x : Value) : State :=
  {s with reg := fun k => if k = d then x else s.reg k}

def entry : State :=
  ⟨0x45b78, 0, fun i => match i with
    | 0 => .stack 96
    | 1 => .stack 112
    | 30 => .image 0x34e4
    | _ => .input i, fun _ => none⟩

def ptr (s : State) (n : Nat) : Value :=
  if n = 31 then .stack s.sp else s.reg n

def allocate (s : State) (n : Nat) : Option State := do
  let sp := s.sp - n
  guard (sp ≥ -608 ∧ sp % 16 = 0)
  return {s with sp}

def store (s : State) (off : Nat) (v : Slot) : Option State := do
  let p := s.sp + off
  guard (p % 8 = 0 ∧ p + 8 ≤ 0)
  return {s with mem := fun i => if i = p then some v else s.mem i}

def word (s : State) (p : Int) : Option Value := do
  guard (s.sp ≤ p ∧ p + 8 ≤ 0 ∧ p % 8 = 0)
  let .word v ← s.mem p | none
  return v

def byte (s : State) (p : Int) : Option Value := do
  let i := p % 8
  guard (s.sp ≤ p ∧ p < 0 ∧ i < 2)
  let .half v ← s.mem (p-i) | none
  return .literal (v / 256^i.toNat % 256)

/-- Decode only the integer, load/store and branch forms on this path.
An unsupported word, pointer use or uninitialized load stops execution.
The only pre-indexed store is the frame save of X29 and X30. -/
def next (parity : Int) (s : State) (w : Nat) : Option State := do
  let d := w % 32
  let n := w / 32 % 32
  let t := w / 1024 % 32
  let m := w / 65536 % 32
  let imm := w / 1024 % 4096
  let off := 8 * (w / 32768 % 64)
  let a := {s with pc := s.pc + 4}
  let target := Relocated.address s.pc w
  if w / 2^22 = 0x344 ∧ n = 31 ∧ d = 31 then
    allocate a imm
  else if w / 2^22 = 0x244 ∧ d < 31 then
    match ptr s n with
    | .stack p => return put a d (.stack (p + imm))
    | .image p => return put a d (.image (p + imm))
    | _ => none
  else if Relocated.kind w = .page ∧ d < 31 then
    return put a d (.image target)
  else if w / 2^21 = 0x550 ∧ w / 32 % 2048 = 31 ∧ m < 31 ∧ d < 31 then
    return put a d (s.reg m)
  else if (w / 2^21 = 0x294 ∨ w / 2^21 = 0x694) ∧ d < 31 then
    return put a d (.literal (w / 32 % 65536))
  else if w = 0x92800008 then
    return put a 8 (.literal (2^64 - 1))
  else if w = 0xa9bf7bfd then
    let b ← allocate a 16
    let c ← store b 0 (.word (s.reg 29))
    store c 8 (.word (s.reg 30))
  else if w / 2^21 = 0x548 ∧ n = 31 ∧ d < 31 ∧ t < 31 then
    let b ← store a off (.word (s.reg d))
    store b (off+8) (.word (s.reg t))
  else if w / 2^22 = 0x3e4 ∧ n = 31 ∧ d < 31 then
    store a (8*imm) (.word (s.reg d))
  else if w / 2^22 = 0x1e4 ∧ n = 31 ∧ d < 31 then
    let .literal v := s.reg d | none
    store a (2*imm) (.half (v % 65536))
  else if w / 2^21 = 0x54a ∧ d < 31 ∧ t < 31 ∧ d ≠ t then
    let .stack p := ptr s n | none
    let x ← word s (p+off)
    let y ← word s (p+off+8)
    return put (put a d x) t y
  else if w / 2^22 = 0x3e5 ∧ d < 31 then
    let .stack p := ptr s n | none
    return put a d (← word s (p+8*imm))
  else if w / 2^22 = 0xe5 ∧ d < 31 then
    let .stack p := ptr s n | none
    return put a d (← byte s (p+imm))
  else if w / 2^24 = 0xb5 ∧ d < 31 then
    let .literal v := s.reg d | none
    return if v = 0 then a else {a with pc := target.toNat}
  else if w / 2^19 = 0x6e0 ∧ d < 31 then
    let .stack p := s.reg d | none
    return if (parity+p) % 2 = 0 then a else {a with pc := target.toNat}
  else if Relocated.kind w = .call then
    return put {a with pc := target.toNat} 30 (.image a.pc)
  else if Relocated.kind w = .branch then
    return {a with pc := target.toNat}
  else none

def execute (f : Nat → Nat) (parity : Int) : Nat → Option State
  | 0 => some entry
  | n+1 => do
    let s ← execute f parity n
    guard (0x838 ≤ s.pc ∧ s.pc < 0x4a158 ∧ s.pc % 4 = 0)
    next parity s (f s.pc)

def fetch := Mach.u32 (Mach.unpack Mach.pages)
def handler (parity : Int) := execute fetch parity 91

structure View where
  pc : Nat
  sp : Int
  x0 : Value
  x1 : Value
  x2 : Value
  x3 : Value
  x4 : Value
  x9 : Value
  x10 : Value
  x18 : Value
  deriving DecidableEq

def view (s : State) : View :=
  ⟨s.pc, s.sp, s.reg 0, s.reg 1, s.reg 2, s.reg 3, s.reg 4, s.reg 9, s.reg 10, s.reg 18⟩

def atCounter : View :=
  ⟨0x214c8, -608, .stack (-368), .image 0x5d570, .image 0x5c228,
   .literal 1, .literal 0, .image 0x60cd0, .literal 1, .input 18⟩

theorem linked : (handler 0).map view = some atCounter := by decide

theorem aligned (sp p : Int) (h : sp % 16 = 0) :
    sp % 2 = 0 ∧ ((BitVec.ofInt 64 (sp+p)).getLsbD 0 = true ↔ p % 2 = 1) := by
  have h2 : sp % 2 = 0 := by omega
  refine ⟨h2, ?_⟩
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, BitVec.toNat_ofInt]
  change ((sp+p) % 18446744073709551616).toNat / 1 % 2 = 1 ↔ p % 2 = 1
  omega

def regs (base sp : Int) (r : CounterTrace.Regs) (s : State) : CounterTrace.Regs :=
  fun i => eval base sp r (ptr s i)

def project (base sp : Int) (r : CounterTrace.Regs) (s : State) : CounterTrace.State :=
  ⟨regs base sp r s, base+s.pc, []⟩

private theorem unchanged {r : CounterTrace.Regs} {d : Nat} {v : Int} (h : r d = v) :
    CounterTrace.put r d v = r := by
  subst v
  funext i
  unfold CounterTrace.put
  split
  · next he => rw [he]
  · rfl

/-- Enter the counter trace with the final live registers. The counter
initializer writes six registers, all with their existing values. -/
theorem handoff (base sp : Int) (r : CounterTrace.Regs) (s : State) (h : view s = atCounter) :
    project base sp r s = CounterTrace.start base (sp-608) (regs base sp r s) ∧
      regs base sp r s 18 = r 18 := by
  simp only [view, atCounter, View.mk.injEq] at h
  obtain ⟨pc, delta, x0, _, _, x3, x4, x9, x10, x18⟩ := h
  have bottom : regs base sp r s 31 = sp-608 := by
    simp [regs, ptr, delta, eval, Int.sub_eq_add_neg]
  have arg : regs base sp r s 0 = sp-608+240 := by
    simp [regs, ptr, x0, eval]
    omega
  have one : regs base sp r s 3 = 1 := by simp [regs, ptr, x3, eval]
  have zero : regs base sp r s 4 = 0 := by simp [regs, ptr, x4, eval]
  have counter : regs base sp r s 9 = base+0x60cd0 := by simp [regs, ptr, x9, eval]
  have amount : regs base sp r s 10 = 1 := by simp [regs, ptr, x10, eval]
  constructor
  · simp only [project, CounterTrace.start, pc, unchanged bottom, unchanged arg,
      unchanged one, unchanged zero, unchanged counter, unchanged amount]
    rfl
  · simp [regs, ptr, x18, eval]

private theorem realized {t : Option State} (h : t.map view = some atCounter) :
    ∃ s, t = some s ∧ view s = atCounter := by
  cases t with
  | none => cases h
  | some s => exact ⟨s, rfl, Option.some.inj h⟩

/-- This is the continuation of CounterTrace.run with the machine state
supplied directly. The final proof requires definitional agreement. -/
def resume (base tls : Int) (v : BitVec 64) (s : CounterTrace.State) :
    Option CounterTrace.State := do
  let a ← CounterTrace.follow base tls v s (CounterTrace.block 0x214c8 2)
  if a.pc = base+0x214d0 then CounterTrace.follow base tls v a (CounterTrace.block 0x214d0 7)
  else if a.pc = base+0x21908 then CounterTrace.follow base tls v a (CounterTrace.block 0x21908 11)
  else none

def run (base sp tls : Int) (v : BitVec 64) (r : CounterTrace.Regs) :
    Option CounterTrace.State := do
  let s ← handler (sp%2)
  resume base tls v (project base sp r s)

theorem exits (base sp tls : Int) (v : BitVec 64) (r : CounterTrace.Regs) (h : sp % 16 = 0) :
    ∃ s, run base sp tls v r = some s ∧
      CounterTrace.result base (sp-608) tls v s ∧ s.regs 18 = r 18 := by
  obtain ⟨s, reached, certified⟩ := realized linked
  obtain ⟨same, kept⟩ := handoff base sp r s certified
  obtain ⟨out, success, facts, preserved⟩ :=
    CounterTrace.exits base (sp-608) tls v (regs base sp r s)
  refine ⟨out, ?_, facts, preserved.trans kept⟩
  unfold run
  rw [(aligned sp 0 h).1, reached]
  simp only [Option.bind_eq_bind, Option.bind_some, same]
  exact success

#print axioms linked
#print axioms aligned
#print axioms handoff
#print axioms exits
end NiuePay.HandlerTrace
