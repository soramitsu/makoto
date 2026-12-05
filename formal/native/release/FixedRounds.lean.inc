import Std

/-! Control projection for ARM64 compression loops. Loads and data operations
may return arbitrary register values at every step. Only the two counter
registers and the zero flag can affect control in the accepted routines. -/
namespace Norito.Native.FixedRounds

inductive Op
  | ordinary (write8 write12 : Bool)
  | set (r n : Nat)
  | add (r n : Nat)
  | cmp (r n : Nat)
  | bne (dest : Nat)
  | ret
  deriving DecidableEq, Repr

def bits (w k n : Nat) := (w >>> k) % 2^n

def writes (ds : List Nat) := Op.ordinary (ds.contains 8) (ds.contains 12)

def decode (pc w : Nat) : Option Op := do
  let d := bits w 0 5
  let n := bits w 5 5
  let k := bits w 10 12
  if w == 0xd65f03c0 then return .ret
  if w &&& 0xff00001f == 0x54000001 then
    let v := bits w 5 19
    if v < 2^18 then return .bne (pc+v)
    guard (2^19-v ≤ pc)
    return .bne (pc-(2^19-v))
  if w &&& 0xffc0001f == 0xf100001f then
    guard (n == 8 || n == 12)
    return .cmp n k
  if [0x52800000,0xd2800000].contains (w &&& 0xffe00000) then
    if d == 8 || d == 12 then return .set d (bits w 5 16)
    return writes [d]
  if [0x91000000,0xd1000000].contains (w &&& 0xffc00000) then
    if w >>> 30 == 2 && n == d && (n == 8 || n == 12) then return .add n k
    return writes [d]
  if w == 0x6f00e400 then return writes []  -- MOVI V0
  if w &&& 0x3a000000 == 0x28000000 then
    let mode := bits w 23 2
    guard (mode == 2 || ((mode == 1 || mode == 3) && n == 31))
    if bits w 22 1 == 1 && bits w 26 1 == 0 then return writes [d, bits w 10 5]
    return writes [] -- only SP may have writeback
  if w &&& 0xbfe00c00 == 0xb8400000 then return writes [d]  -- unscaled LDR
  if [0xb9400000,0xb9000000].contains (w &&& 0xbfc00000) ||
     w &&& 0x3fa0fc00 == 0x38206800 then
    if bits w 22 1 == 1 then return writes [d]
    return writes []
  if w &&& 0xfffffc00 == 0x5ac00800 || w &&& 0x9f000000 == 0x90000000 ||
     w == 0x927df10a || w &&& 0x7fa00000 == 0x13800000 ||
     (w &&& 0x1f000000 == 0x0a000000 && bits w 29 2 != 3) ||
     w &&& 0x7fe0fc00 == 0x0b000000 then return writes [d]
  none

def lift (ws : List Nat) := (ws.zipIdx.mapM fun (w,i) => decode i w).map List.toArray

structure Regs (α β : Type) where
  x8 : α
  x12 : α
  z : β
  deriving Repr, DecidableEq

def getR (s : Regs α β) (r : Nat) := if r = 8 then s.x8 else s.x12
def putR (s : Regs α β) (r : Nat) (v : α) : Regs α β :=
  if r = 8 then {s with x8 := v} else {s with x12 := v}

abbrev Abs := Regs (Option Nat) (Option Bool)
abbrev Concrete := Regs Nat Bool

def W := 2^64

-- A missing value represents every possible value at that register or flag.
def absStep (o : Op) (pc : Nat) (s : Abs) : Option (Nat × Abs) :=
  match o with
  | .ordinary a b => some (pc+1, {s with x8 := if a then none else s.x8,
                                         x12 := if b then none else s.x12})
  | .set r n => some (pc+1, putR s r (some n))
  | .add r n => some (pc+1, putR s r ((getR s r).map fun v => (v+n)%W))
  | .cmp r n => some (pc+1, {s with z := (getR s r).map (· == n)})
  | .bne t => s.z.map fun z => (if z then pc+1 else t, s)
  | .ret => none

def concreteStep (o : Op) (pc : Nat) (s : Concrete) (arbitrary : Nat × Nat) : Nat × Concrete :=
  match o with
  | .ordinary a b => (pc+1, {s with x8 := if a then arbitrary.1 else s.x8,
                                    x12 := if b then arbitrary.2 else s.x12})
  | .set r n => (pc+1, putR s r n)
  | .add r n => (pc+1, putR s r ((getR s r + n)%W))
  | .cmp r n => (pc+1, {s with z := getR s r == n})
  | .bne t => (if s.z then pc+1 else t,s)
  | .ret => (pc,s)

def Covers (a : Option α) (v : α) := ∀ k, a = some k → v = k
def CoversRegs (a : Abs) (c : Concrete) :=
  Covers a.x8 c.x8 ∧ Covers a.x12 c.x12 ∧ Covers a.z c.z

theorem coversGet (h : CoversRegs a c) (r : Nat) : Covers (getR a r) (getR c r) := by
  unfold getR
  split <;> simp_all [CoversRegs]

theorem coversPut (h : CoversRegs a c) (v : Covers x y) :
    CoversRegs (putR a r x) (putR c r y) := by
  unfold putR
  split <;> simp_all [CoversRegs]

theorem coversMap {α β : Type} {x : Option α} {v : α} (f : α → β) (h : Covers x v) :
    Covers (x.map f) (f v) := by
  cases x <;> simp_all [Covers]

theorem sim (h : CoversRegs a c) (t : absStep op pc a = some (pc',a')) (v : Nat × Nat) :
    (concreteStep op pc c v).1 = pc' ∧ CoversRegs a' (concreteStep op pc c v).2 := by
  cases op with
  | ordinary x y =>
    cases x <;> cases y <;> simp [absStep] at t <;> obtain ⟨rfl,rfl⟩ := t <;>
      simp_all [concreteStep, CoversRegs, Covers]
  | set r n =>
    simp [absStep] at t
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,coversPut h (by simp [Covers])⟩
  | add r n =>
    simp [absStep] at t
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,coversPut h (coversMap _ (coversGet h r))⟩
  | cmp r n =>
    simp [absStep] at t
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,h.1,h.2.1,coversMap _ (coversGet h r)⟩
  | bne tpc =>
    cases eq : a.z with
    | none => simp [absStep,eq] at t
    | some z =>
      have hz := h.2.2 _ eq
      simp [absStep,eq] at t
      obtain ⟨rfl,rfl⟩ := t
      exact ⟨by simp [concreteStep,hz],h⟩
  | ret => simp [absStep] at t

def checked (ops : Array Op) : Nat → Nat → Abs → Bool
  | 0, _, _ => false
  | k+1, pc, s =>
    match ops[pc]? with
    | some o => if o = .ret then k == 0 else
      match absStep o pc s with
      | some (next,s') => checked ops k next s'
      | none => false
    | none => false

def returns (ops : Array Op) (oracle : Nat → Nat × Nat) : Nat → Nat → Concrete → Bool
  | 0, _, _ => false
  | k+1, pc, s =>
    match ops[pc]? with
    | some o => if o = .ret then k == 0 else
      let (next,s') := concreteStep o pc s (oracle k)
      returns ops oracle k next s'
    | none => false

theorem sound (ops : Array Op) (oracle : Nat → Nat × Nat) (k pc : Nat) (a : Abs) (s : Concrete)
    (h : CoversRegs a s) (ok : checked ops k pc a = true) : returns ops oracle k pc s = true := by
  induction k generalizing pc a s with
  | zero => simp [checked] at ok
  | succ k ih =>
    cases io : ops[pc]? with
    | none => simp [checked,io] at ok
    | some o =>
      by_cases ret : o = .ret
      · simpa [checked,returns,io,ret] using ok
      · simp only [checked,io,ret,if_false] at ok
        cases eq : absStep o pc a with
        | none => simp [eq] at ok
        | some pair =>
          obtain ⟨next,a'⟩ := pair
          have hs := sim h eq (oracle k)
          simp only [returns,io,ret,if_false,hs.1]
          exact ih next a' _ hs.2 (by simpa [eq] using ok)

end Norito.Native.FixedRounds
