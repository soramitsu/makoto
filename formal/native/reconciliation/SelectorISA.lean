import SelectorISACode

/-!
Typed SIMD execution for the residual sample, linked words 171 through
748. X13 denotes the base of 257 available kind bytes. The only modified
scalar register is X8, first a pointer, then a word. Q spills are indexed
in 16-byte units and confined below byte 320 of the frame. No stack or
vector contents are assumed at entry. A missing value, unsupported width
or out-of-bounds access stops execution.

Registers use finite lane functions in little-endian order. The lane
types enforce the width. Widening selects exactly one half. The scalar
ADDP result has a zero upper lane.
-/
namespace NiuePay.Selector.ISA
set_option autoImplicit false
set_option maxRecDepth 32768

inductive Vec where
  | b (x : Fin 16 → BitVec 8)
  | h (x : Fin 8 → BitVec 16)
  | s (x : Fin 4 → BitVec 32)
  | d (x : Fin 2 → BitVec 64)

inductive Scalar where
  | unset
  | ptr (offset : Nat)
  | word (v : BitVec 64)

abbrev Bank := Nat → Option Vec

structure State where
  x8 : Scalar
  v : Bank
  stack : Bank

def put (bank : Bank) (dst : Nat) (value : Vec) : Bank :=
  fun j => if j = dst then some value else bank j

def State.write (t : State) (dst : Nat) (value : Vec) : State :=
  {t with v := put t.v dst value}

def State.store (t : State) (slot : Nat) (value : Vec) : State :=
  {t with stack := put t.stack slot value}

abbrev Window := Fin 257 → BitVec 8

def load (kind : Window) (offset : Nat) : Option Vec :=
  if h : offset + 16 ≤ 257 then
    some (.b fun j => kind ⟨offset + j.val, by omega⟩)
  else none

def widenIndex {n : Nat} (high : Bool) (j : Fin n) : Fin (2*n) :=
  ⟨if high then n + j.val else j.val, by split <;> omega⟩

def step (kind : Window) (t : State) (w : Nat) : Option State := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let op := w &&& 0xffe0fc00
  let fixed := w &&& 0xfffffc00
  let wide := fixed &&& 0xbfffffff
  let high := w / 1073741824 % 2 == 1
  -- USHLL and USHLL2. Only zero shifts are used.
  if wide = 0x2f08a400 then
    let .b v ← t.v a | none
    return t.write d (.h fun j => (v (widenIndex high j)).zeroExtend 16)
  if wide = 0x2f10a400 then
    let .h v ← t.v a | none
    return t.write d (.s fun j => (v (widenIndex high j)).zeroExtend 32)
  if wide = 0x2f20a400 then
    let .s v ← t.v a | none
    return t.write d (.d fun j => (v (widenIndex high j)).zeroExtend 64)
  if op = 0x4e201c00 then
    let .d x ← t.v a | none
    let .d y ← t.v b | none
    return t.write d (.d fun j => x j &&& y j)
  if op = 0x4ee08400 then
    let .d x ← t.v a | none
    let .d y ← t.v b | none
    return t.write d (.d fun j => x j + y j)
  -- EXT with immediate 15, CMEQ and NOT.
  if op = 0x6e007800 then
    let .b x ← t.v a | none
    let .b y ← t.v b | none
    return t.write d (.b fun j => if j.val = 0 then x 15 else y ⟨j.val - 1, by omega⟩)
  if op = 0x6e208c00 then
    let .b x ← t.v a | none
    let .b y ← t.v b | none
    return t.write d (.b fun j => if x j = y j then 255 else 0)
  if fixed = 0x6e205800 then
    let .b x ← t.v a | none
    return t.write d (.b fun j => ~~~(x j))
  -- MOV X8,X13, LD1R with postincrement, MOVZ W8, DUP X8.
  if w = 0xaa0d03e8 then return {t with x8 := .ptr 0}
  if fixed = 0x4ddfc000 then
    guard (a = 8)
    let .ptr i := t.x8 | none
    if h : i < 257 then
      return {(t.write d (.b fun _ => kind ⟨i, h⟩)) with x8 := .ptr (i+1)}
    else none
  if w &&& 0xffe0001f = 0x52800008 then
    return {t with x8 := .word (BitVec.ofNat 64 (w/32%65536))}
  if fixed = 0x4e080c00 then
    guard (a = 8)
    let .word v := t.x8 | none
    return t.write d (.d fun _ => v)
  -- LDUR Q with a nonnegative offset from X13, LDR Q from X8.
  if w &&& 0xfff00c00 = 0x3cc00000 then
    guard (a = 13)
    return t.write d (← load kind (w/4096%256))
  let mem := w &&& 0xffc00000
  let imm := w/1024%4096
  if mem = 0x3dc00000 && a = 8 then
    let .ptr i := t.x8 | none
    return t.write d (← load kind (i + 16*imm))
  -- STR/LDR and STP/LDP with SP and nonnegative, aligned offsets.
  if mem = 0x3d800000 then
    guard (a = 31 ∧ 1 ≤ imm ∧ imm < 20)
    return t.store imm (← t.v d)
  if mem = 0x3dc00000 then
    guard (a = 31 ∧ 1 ≤ imm ∧ imm < 20)
    return t.write d (← t.stack imm)
  let off := w / 32768 % 128
  let e := w / 1024 % 32
  if mem = 0xad000000 then
    guard (a = 31 ∧ 1 ≤ off ∧ off+1 < 20)
    return (t.store off (← t.v d)).store (off+1) (← t.v e)
  if mem = 0xad400000 then
    guard (a = 31 ∧ 1 ≤ off ∧ off+1 < 20 ∧ d ≠ e)
    return (t.write d (← t.stack off)).write e (← t.stack (off+1))
  -- MOV (ORR with equal operands), horizontal ADDP and FMOV.
  if op = 0x4ea01c00 then
    guard (a = b)
    return t.write d (← t.v a)
  if fixed = 0x5ef1b800 then
    let .d x ← t.v a | none
    return t.write d (.d fun j => if j = 0 then x 0 + x 1 else 0)
  if fixed = 0x9e660000 then
    guard (d = 8)
    let .d x ← t.v a | none
    return {t with x8 := .word (x 0)}
  none

def block (kind : Window) : List Nat → State → Option State
  | [], t => some t
  | w :: ws, t => (step kind t w).bind (block kind ws)

def start : State := ⟨.unset, fun _ => none, fun _ => none⟩

def executeWindow (words : List Nat) (kind : Window) : Option (BitVec 64) := do
  let t ← block kind words start
  let .word x := t.x8 | none
  return x

def run (words : List Nat) (kind : Bytes) : Option (BitVec 64) :=
  executeWindow words fun j => kind j.val

/-- Even for a different supported instruction stream, only this prefix
can affect execution. No bytes beyond the slice enter the machine. -/
theorem samePrefix (words : List Nat) (x y : Bytes)
    (h : ∀ i, i ≤ 256 → x i = y i) : run words x = run words y := by
  unfold run
  have eq : (fun j : Fin 257 => x j.val) = (fun j : Fin 257 => y j.val) := by
    funext j
    exact h j.val (by omega)
  rw [eq]

#print axioms samePrefix
end NiuePay.Selector.ISA
