import Std
import HeapGmpData

/-! The __gmpz_realloc body that called the watched resize. This is
a partial interpretation for one path through the pinned Darwin helper.
It starts after the frame prologue with X0 pointing at the counter
header, X1 = 2, capacity 1 and signed size 0. It stops before the frame
restores. The recorded link address identifies the BLR continuation.
Assume the callback slot, a normal callback returning the recorded
pointer with a new allocation identity, and preservation of the header
and X19/X20. The identity is a model tag, not part of an ARM register.
Neither stack traffic nor the calling GMP add is interpreted here. -/
namespace NiuePay.HeapGmp
open HeapGmpData
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def col (raw i : Nat) := (raw >>> (64*i)) % 2^64
def observed := col sample
def word (i : Nat) := (sample >>> (768+32*i)) % 2^32
def pc (i : Nat) := observed 9 + i*4

theorem binding :
    observed 8 % 4096 = 0 ∧ observed 9 = observed 8 + 0x129f4 ∧
    observed 0 = pc 18 ∧ observed 1 = observed 8 + 0x5c0f8 ∧
    col header 0 = 1319 ∧ col header 3 = 1320 ∧ col header 4 = observed 3 ∧ col header 5 = 16 ∧
    col old 2 = 1320 ∧ col new 2 = 1320 ∧
    col old 3 = col release 1 ∧ col old 4 = observed 4 ∧ col old 5 = observed 5 ∧
    col new 3 = col claim 1 ∧ col new 4 = observed 7 ∧ col new 5 = observed 6 ∧
    col release 2 = 8 ∧ col release 3 = 0 ∧ col claim 2 = 16 ∧
    col release 1 ≠ col claim 1 ∧ observed 7 = observed 10 ∧ observed 11 = 2 := by
  decide +kernel

inductive Effect where
  | read (addr bytes value : Nat)
  | call (link target ptr id oldBytes newBytes : Nat)
  | store (addr bytes value id : Nat)
  deriving DecidableEq

structure CPU where
  ip : Nat := 3
  x0 : Nat := col header 4
  tag : Nat := col header 3
  x1 : Nat := 2
  x2 : Nat := 0
  x8 : Nat := 0
  x9 : Nat := 0
  x19 : Nat := 0
  x20 : Nat := 0
  test : Bool := false
  effects : List Effect := []

def imm (w shift width : Nat) := (w >>> shift) % 2^width

/-- Only reached encodings are admitted. The comparisons below use
the single condition consumed by each following instruction. All
signed compare operands on this path are nonnegative. -/
def step (w : Nat) (s : CPU) : Option CPU := do
  let next := {s with ip := s.ip+1}
  if w == 0xf100043f then return {next with test := decide (s.x1 > 1)}
  if w == 0x9a9fc434 then return {next with x20 := if s.test then s.x1 else 1}
  if w == 0x52b00008 then return {next with x8 := imm w 5 16 <<< 16}
  if w == 0xeb08003f then return {next with test := decide (s.x1 ≥ s.x8)}
  if w == 0x5400038a || w == 0x54000102 then
    return {next with ip := if s.test then s.ip + imm w 5 19 else next.ip}
  if w == 0xaa0003f3 then return {next with x19 := s.x0}
  if w == 0xb9800008 then
    guard (s.x0 == col header 4)
    let cap := col old 5 / 8
    return {next with x8 := cap, effects := .read s.x0 4 cap :: s.effects}
  if w == 0x340001e8 then
    return {next with ip := if s.x8 % 2^32 == 0 then s.ip + imm w 5 19 else next.ip}
  if w == 0xd0000249 then
    let pages := imm w 5 19 * 4 + imm w 29 2
    return {next with x9 := ((pc s.ip)/4096 + pages)*4096}
  if w == 0x9103e129 then return {next with x9 := s.x9 + imm w 10 12}
  if w == 0xf9400129 then
    guard (s.x9 == observed 1)
    return {next with x9 := observed 2, effects := .read s.x9 8 (observed 2) :: s.effects}
  if w == 0xf9400660 then
    let addr := s.x19 + 8 * imm w 10 12
    guard (addr == col header 4 + 8)
    let effects := Effect.read addr 8 (col old 4) :: s.effects
    return {next with x0 := col old 4, tag := col old 3, effects := effects}
  if w == 0xd37df101 then return {next with x1 := (s.x8 <<< (64 - imm w 16 6)) % 2^64}
  if w == 0xd37df282 then return {next with x2 := (s.x20 <<< (64 - imm w 16 6)) % 2^64}
  if w == 0xd63f0120 then
    let call := Effect.call (pc next.ip) s.x9 s.x0 s.tag s.x1 s.x2
    return {next with x0 := observed 7, tag := col claim 1, effects := call :: s.effects}
  if w == 0xb9400668 then
    let addr := s.x19 + 4 * imm w 10 12
    guard (addr == col header 4 + 4)
    return {next with x8 := col release 3, effects := .read addr 4 (col release 3) :: s.effects}
  if w == 0x7100011f then return {next with test := s.x8.testBit 31}
  if w == 0x5a885508 then return {next with x8 := if s.test then 2^32 - s.x8 else s.x8}
  if w == 0xeb08029f then return {next with test := decide (s.x20 ≥ s.x8)}
  if w == 0xf9000660 then
    return {next with effects := .store (s.x19 + 8 * imm w 10 12) 8 s.x0 s.tag :: s.effects}
  if w == 0xb9000274 then
    return {next with effects := .store (s.x19 + 4 * imm w 10 12) 4 (s.x20 % 2^32) 0 :: s.effects}
  none

def run (code : Nat → Nat) (s : CPU) : Nat → Option (List Effect)
  | 0 => if s.ip = 32 then some s.effects.reverse else none
  | k+1 => (step (code s.ip) s).bind fun next => run code next k

def expected : List Effect := [
  .read (observed 3) 4 1,
  .read (observed 1) 8 (observed 2),
  .read (observed 3+8) 8 (observed 4),
  .call (observed 0) (observed 2) (observed 4) (col release 1) (observed 5) (observed 6),
  .read (observed 3+4) 4 0,
  .store (observed 3+8) 8 (observed 10) (col new 3),
  .store (observed 3) 4 (observed 11) 0]

theorem execution : run word {} 22 = some expected := by decide +kernel

/-- With the exception of the callback slot, every direct load and
store in the body is confined to the header. Neither limb array is
dereferenced by this part of the helper. -/
def confined : Effect → Bool
  | .read a n _ | .store a n _ _ =>
    decide ((a = observed 1 ∧ n = 8 ∨ col header 4 ≤ a ∧ a+n ≤ col header 4 + col header 5) ∧
      a+n ≤ 2^64 ∧ (a+n ≤ col old 4 ∨ col old 4 + col old 5 ≤ a) ∧
      (a+n ≤ col new 4 ∨ col new 4 + col new 5 ≤ a))
  | .call .. => true

theorem headerBounds {effects : List Effect} (done : run word {} 22 = some effects)
    {e : Effect} (mem : e ∈ effects) : confined e = true := by
  rw [execution] at done
  have eq := Option.some.inj done
  subst effects
  exact List.all_eq_true.mp (by decide +kernel : expected.all confined = true) _ mem

theorem controls :
    run word {x1 := 1} 22 ≠ some expected ∧
    run word {x1 := 2^31} 22 = none ∧
    run (fun i => if i = 17 then 0xd63f0100 else word i) {} 22 = none ∧
    run (fun i => if i = 30 then 0xb9000274 else word i) {} 22 ≠ some expected ∧
    run (fun i => if i = 14 then 0xf9400129 else word i) {} 22 ≠ some expected := by
  decide +kernel

#print axioms binding
#print axioms execution
#print axioms headerBounds
#print axioms controls
end NiuePay.HeapGmp
