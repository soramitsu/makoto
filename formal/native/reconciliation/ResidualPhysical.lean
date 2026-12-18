import ResidualBytes

/-!
One addressed representation for all four cuts. A cell holds a scalar,
a symbolic physical base, a saved ABI word, or a still-uninitialized
location. Moving a value preserves its provenance. Arithmetic consumes
defined scalars and discards provenance. Indexed loads require the
unmodified cursor of this cut. Stack slots are in units of eight bytes
from the low end of the caller's 544-byte reservation.
-/
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

inductive Mode where | entry | fast | checked

structure Context where
  mode : Mode
  n : Lengths
  opening : Totals
  i : Word
  row : Row
  changes : Word

inductive Cell where
  | dead
  | scalar (w : Word)
  | index
  | initial (field : Nat)
  | length (col : Nat)
  | descriptor (col : Nat)
  | column (col : Nat)
  | ledger
  | savedX (reg : Nat)
  | savedD (reg : Nat)
  deriving BEq

abbrev Cells := Nat → Cell

def fill (b : Cells) (j : Nat) (v : Cell) : Cells :=
  fun k => if j = k then v else b k

def len (n : Lengths) : Nat → Word
  | 0 => n.kind
  | 1 => n.scheduled
  | 2 => n.collected
  | 3 => n.waived
  | 4 => n.count
  | 5 => n.assessedCount
  | 6 => n.assessedFee
  | _ => n.flags

def Cell.number (c : Context) : Cell → Word
  | .scalar w => w
  | .initial j => Entry.opening c.opening j
  | .length j => len c.n j
  | .index => c.i
  | _ => 0

def Cell.numeric : Cell → Bool
  | .scalar _ | .initial _ | .length _ | .index => true
  | _ => false

structure CPU where
  x : Cells
  vec : Cells
  stack : Cells
  out : Cells
  sp : Nat
  writes : Nat := 0
  test : Entry.Test := .unset
  zero : Bool := false
  carry : Word := 0
  z : Checked.Flag := Checked.flagOf False
  c : Checked.Flag := Checked.flagOf False

def CPU.write (s : CPU) (d : Nat) (v : Cell) : CPU := {s with x := fill s.x d v}

def CPU.bank (s : CPU) (c : Context) : Bank := fun j => (s.x j).number c

def call : CPU :=
  { x := fun
      | 0 => .ledger
      | 31 => .scalar 0
      | j => if j < 8 then .descriptor (j-1) else if 18 ≤ j then .savedX j else .dead
    vec := fun j => if 8 ≤ j ∧ j < 16 then .savedD j else .dead
    stack := fun j => if j = 68 then .descriptor 7 else .dead
    out := Cell.initial
    sp := 68 }

-- STP D15,D14 starts the frame. The final saved pair is X29,X30.
def saveSlot (j : Nat) : Cell :=
  if j = 68 then .descriptor 7
  else if j < 48 then .dead
  else if j < 56 then .savedD (63-j)
  else if j < 66 then .savedX (84-j)
  else .savedX (j-37)

def columns : Nat → Cell
  | 0 => .ledger
  | 13 => .column 0
  | 20 => .column 1
  | 21 => .column 2
  | 22 => .column 3
  | 23 => .column 4
  | 24 => .column 5
  | 5 => .column 6
  | 7 => .column 7
  | 8 => .index
  | 18 => .savedX 18
  | 19 => .length 7
  | 31 => .scalar 0
  | _ => .dead

def resume (h : Head) (d : Totals) : CPU :=
  let common : Cells := fun
    | 9 => .scalar d.qh
    | 10 => .scalar d.ql
    | 12 => .scalar d.pl
    | 14 => .scalar d.ph
    | j => columns j
  let base : CPU :=
    { x := common, vec := fun _ => .dead, stack := fill saveSlot 45 (.column 0),
      out := Cell.initial, sp := 0 }
  match h with
  | .checked =>
    {base with
      x := fun
        | 30 => .scalar d.m
        | 3 => .scalar d.sh
        | 27 => .scalar d.sl
        | 6 => .scalar d.wh
        | 2 => .scalar d.wl
        | 15 => .scalar d.p
        | j => common j
      stack := fill (fill base.stack 46 (.scalar d.ch)) 47 (.scalar d.cl)}
  | _ =>
    {base with
      x := fun
        | 27 => .scalar d.ch
        | 30 => .scalar d.cl
        | 25 => .scalar d.wh
        | 26 => .scalar d.wl
        | 28 => .scalar d.p
        | 15 => .initial 7
        | j => common j
      stack := fun
        | 40 => .scalar d.sl
        | 41 => .scalar d.sh
        | 42 => .scalar d.m
        | 43 => .initial 5
        | 44 => .initial 6
        | 46 => .initial 3
        | 47 => .initial 4
        | j => base.stack j}

-- Only locations that survive the cut must agree. All other cells of
-- resume are dead and cannot be read until initialized again.
def loop (ctx : Context) (h : Head) (s : CPU) : Option Stop := do
  guard (s.sp = 0 ∧ s.writes = 0)
  guard ([0,13,20,21,22,23,24,5,7,18,19,31].all (fun j => s.x j == columns j))
  guard (s.stack 45 == .column 0)
  guard ((List.range 21).all (fun j => s.stack (48+j) == saveSlot (48+j)))
  guard ([8,9,10,12,14].all (fun j => (s.x j).numeric))
  let x := s.bank ctx
  let slot := fun j => (s.stack j).number ctx
  match h with
  | .checked =>
    guard ([30,3,27,6,2,15].all (fun j => (s.x j).numeric))
    guard ((s.stack 46).numeric && (s.stack 47).numeric)
    return .loop h (x 8) ⟨x 30,x 3,x 27,slot 46,slot 47,x 6,x 2,x 15,x 9,x 10,x 14,x 12⟩
  | _ =>
    guard ([27,30,25,26,28].all (fun j => (s.x j).numeric))
    guard ([40,41,42].all (fun j => (s.stack j).numeric))
    guard (s.x 15 == .initial 7 && s.stack 43 == .initial 5 && s.stack 44 == .initial 6 &&
           s.stack 46 == .initial 3 && s.stack 47 == .initial 4)
    return .loop h (x 8) ⟨slot 42,slot 41,slot 40,x 27,x 30,x 25,x 26,x 28,x 9,x 10,x 14,x 12⟩

def finish (ctx : Context) (s : CPU) (w : Nat) : Option Stop := do
  guard (w = 0xd65f03c0 ∧ s.sp = 68)
  guard (s.stack 68 == .descriptor 7)
  guard ((List.range 13).all (fun j => s.x (18+j) == .savedX (18+j)))
  guard ((List.range 8).all (fun j => s.vec (8+j) == .savedD (8+j)))
  guard ((s.x 0).numeric && (s.x 1).numeric)
  guard (s.writes = 0 ∨ s.writes = 12)
  return .done ⟨ledger (fun j => (s.out j).number ctx), s.bank ctx 0, (s.bank ctx 1).toNat⟩

-- The separate packed-lane proof supplies X8. Require the actual kind
-- base, kill the entire 320-byte scratch area and all vector registers.
def sample (ctx : Context) (s : CPU) : Option CPU := do
  guard (s.sp = 0 ∧ (s.x 13 == .column 0))
  return {(s.write 8 (.scalar ctx.changes)) with
    vec := fun _ => .dead
    stack := fun j => if j < 40 then .dead else s.stack j}

def access (s : CPU) (base slot reg : Nat) (read fp : Bool) : Option CPU := do
  guard (fp ∨ (reg < 31 ∧ reg ≠ 18))
  let bank := if fp then s.vec else s.x
  if base = 31 then
    let p := s.sp + slot
    guard (p ≤ 68)
    if read then
      let v := s.stack p
      guard (!(v == .dead))
      if fp then return {s with vec := fill s.vec reg v}
      return s.write reg v
    guard (p < 68 ∧ (p < 48 ∨ s.sp = 48))
    let v := bank reg
    guard (!(v == .dead))
    return {s with stack := fill s.stack p v}
  guard (!fp)
  match s.x base with
  | .descriptor j =>
    guard (read ∧ slot < 2)
    return s.write reg (if slot = 0 then .column j else .length j)
  | .ledger =>
    guard (slot < 12)
    if read then return s.write reg (s.out slot)
    -- All publications write the twelve consecutive slots in order.
    -- Track the next required offset, rejecting gaps and repeated stores.
    guard (slot = s.writes ∧ (s.x reg).numeric)
    return {s with out := fill s.out slot (s.x reg), writes := slot + 1}
  | _ => none

def indirect (ctx : Context) (s : CPU) (a b d : Nat) (short : Bool) : Option CPU := do
  guard (s.x b == .index)
  let .column col := s.x a | none
  guard (Bytes.stride col = if short then 1 else 8)
  let r := ctx.row
  let v := match col with
    | 0 => byte r.k
    | 1 => r.s
    | 2 => r.c
    | 3 => r.w
    | 4 => r.n
    | 5 => r.ac
    | 6 => r.af
    | _ => byte r.f
  return s.write d (.scalar v)

def transfer (s : CPU) (w : Nat) : Option CPU := do
  let a := w / 32 % 32
  let d := w % 32
  let e := w / 1024 % 32
  let op := w &&& 0xffc00000
  let imm := w / 32768 % 128
  guard (d ≠ e)
  let pre := op == 0x6d800000
  let post := op == 0x6cc00000
  let fp := w / 16777216 == 0x6d || w / 16777216 == 0x6c
  let load := w / 4194304 % 2 == 1
  guard (if pre then a = 31 ∧ imm = 108 ∧ s.sp = 68 else imm < 64)
  guard (!post ∨ (a = 31 ∧ imm = 20 ∧ s.sp = 48))
  let t := if pre then {s with sp := 48} else s
  let off := if pre || post then 0 else imm
  let t ← access t a off d load fp
  let t ← access t a (off+1) e load fp
  return if post then {t with sp := 68} else t

end NiuePay.A64.Residual.Physical
