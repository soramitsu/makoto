import LinkedMach
import LinkedMachImage
import Relocated

/-! Projection of the two linked panic paths after the private prefix.
Addresses are mathematical integers. Interpret normal memory and one
relaxed atomic event, assuming a valid mapping, the accessible private
frame and the eagerly bound descriptor. Stop at each call target. -/
namespace NiuePay.CounterTrace
open Relocated
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive Action where
  | atomic
  | test (target : Int)
  | copy (rd rn : Nat)
  | page (rd : Nat) (offset : Int)
  | add (rd rn imm : Nat)
  | pair (a b off : Nat)
  | load (rd rn : Nat)
  | blr (rn : Nat)
  | bl (target : Int)
  deriving DecidableEq

/-- Only accept the forms used by the two paths. Register 31 denotes
SP in ADD and as the store base. MOV here is ORR with XZR on the left. -/
def decode (pc w : Nat) : Option Action :=
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  if w = 0xf82a0129 then some .atomic
  else if w / 2^19 = 0x16ff ∧ d = 9 then some (.test (address pc w))
  else if w / 2^21 = 0x550 ∧ w / 32 % 2048 = 31 ∧ m < 31 ∧ d < 31 then some (.copy d m)
  else if kind w = .page ∧ d < 31 then some (.page d (address pc w))
  else if w / 2^22 = 0x244 ∧ d < 31 then some (.add d n (w / 1024 % 4096))
  else if w / 2^21 = 0x548 ∧ n = 31 ∧ d < 31 ∧ w / 1024 % 32 < 31 then
    some (.pair d (w / 1024 % 32) (8 * (w / 32768 % 64)))
  else if w / 1024 = 0x3e5000 ∧ d < 31 ∧ n < 31 then some (.load d n)
  else if w = 0xd63f0120 then some (.blr n)
  else if kind w = .call then some (.bl (address pc w))
  else none

def block (pc count : Nat) : List (Option Action) :=
  (List.range count).map fun i =>
    let p := pc + i*4
    decode p (Mach.u32 (Mach.unpack Mach.pages) p)

def pairOps : List Action := [.atomic, .test 0x21908]
def low : List Action := [.copy 23 4, .copy 19 3, .copy 8 0, .page 0 0x60000,
  .add 0 0 0xc00, .load 9 0, .blr 9]
def high : List Action := [.add 8 31 24, .page 9 0x21000, .add 9 9 0xc30, .pair 8 9 48,
  .add 8 31 8, .page 9 0x13000, .add 9 9 0xb30, .pair 8 9 64,
  .page 1 0x51000, .add 1 1 0x97d, .bl 0x445c0]

theorem linked : block 0x214c8 2 = pairOps.map some ∧
    block 0x214d0 7 = low.map some ∧ block 0x21908 11 = high.map some := by decide

inductive Access where
  | rmw (atAddr : Int) (event : Event)
  | read (atAddr value : Int)
  | write (atAddr value : Int)

abbrev Regs := Nat → Int
def put (r : Regs) (d : Nat) (v : Int) : Regs := fun i => if i = d then v else r i

structure State where
  regs : Regs
  pc : Int
  trace : List Access

def stepOp (base tls : Int) (v : BitVec 64) (s : State) (op : Action) : State :=
  let r := s.regs
  let more := { s with pc := s.pc+4 }
  match op with
  | .atomic =>
      let e : Event := ⟨v, v + BitVec.ofInt 64 (r 10), v⟩
      { more with regs := put r 9 e.returned.toNat, trace := s.trace ++ [.rmw (r 9) e] }
  | .test off =>
      if (BitVec.ofInt 64 (r 9)).getLsbD 63 then { s with pc := base+off } else more
  | .copy d n => { more with regs := put r d (r n) }
  | .page d off => { more with regs := put r d (base+off) }
  | .add d n imm => { more with regs := put r d (r n + imm) }
  | .pair a b off =>
      let p := r 31 + off
      { more with trace := s.trace ++ [.write p (r a), .write (p+8) (r b)] }
  | .load d n => { more with regs := put r d tls, trace := s.trace ++ [.read (r n) tls] }
  | .blr n => ⟨put r 30 (s.pc+4), r n, s.trace⟩
  | .bl off => ⟨put r 30 (s.pc+4), base+off, s.trace⟩

def start (base sp : Int) (r : Regs) : State :=
  let a := put (put (put (put r 31 sp) 0 (sp+240)) 3 1) 4 0
  ⟨put (put a 9 (base+0x60cd0)) 10 1, base+0x214c8, []⟩

def follow (base tls : Int) (v : BitVec 64) (s : State) (ops : List (Option Action)) :
    Option State :=
  ops.foldl (fun a op => do return stepOp base tls v (← a) (← op)) (some s)

def run (base sp tls : Int) (v : BitVec 64) (r : Regs) : Option State := do
  let s ← follow base tls v (start base sp r) (block 0x214c8 2)
  if s.pc = base+0x214d0 then follow base tls v s (block 0x214d0 7)
  else if s.pc = base+0x21908 then follow base tls v s (block 0x21908 11)
  else none

def result (base sp tls : Int) (v : BitVec 64) : State → Prop := fun s =>
  s.regs 31 = sp ∧
  if 2^63 ≤ v.toNat then
    s.pc = base+0x445c0 ∧ s.regs 30 = base+0x21934 ∧ s.regs 1 = base+0x5197d ∧
    s.trace = [.rmw (base+0x60cd0) (increment v),
      .write (sp+48) (sp+24), .write (sp+56) (base+0x21c30),
      .write (sp+64) (sp+8), .write (sp+72) (base+0x13b30)]
  else
    s.pc = tls ∧ s.regs 30 = base+0x214ec ∧ s.regs 0 = base+0x60c00 ∧
    s.regs 8 = sp+240 ∧ s.regs 19 = 1 ∧ s.regs 23 = 0 ∧
    s.trace = [.rmw (base+0x60cd0) (increment v), .read (base+0x60c00) tls]

theorem exits (base sp tls : Int) (v : BitVec 64) (r : Regs) :
    ∃ s, run base sp tls v r = some s ∧ result base sp tls v s ∧ s.regs 18 = r 18 := by
  have flag : v[63] = true ↔ 2^63 ≤ v.toNat := by
    simpa using (show v.getLsbD 63 = true ↔ 2^63 ≤ v.toNat from oldHighBit v)
  have restore : BitVec.ofInt 64 (v.toNat : Int) = v := by simp
  unfold run
  rw [linked.1, linked.2.1, linked.2.2]
  by_cases h : 2^63 ≤ v.toNat <;>
    have bit := flag <;> simp only [h, iff_true, iff_false] at bit <;>
    simp [pairOps, low, high, start, follow, stepOp, result, put, increment,
          restore, bit, h, Int.add_assoc]

#print axioms linked
#print axioms exits
end NiuePay.CounterTrace

