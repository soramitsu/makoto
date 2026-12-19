import ResidualCode

/-!
The mixed cut of the linked residual kernel. Only the data path from
word 805 to its backedge or the common epilogue at 976 is modeled here.
The scalar trace proof separately checks the frame, restoration, pointer
identities and every effective address. Indexed loads below consume the
row those addresses select. Registers are numbered as in the encoding.
-/
namespace NiuePay.A64.Residual
open NiuePay.Batch Adaptive
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option autoImplicit false

abbrev Bank := Nat → Word

def put (xs : Bank) (d : Nat) (v : Word) : Bank := fun j => if j = d then v else xs j

def ledger (xs : Bank) : Totals :=
  ⟨xs 0, xs 1, xs 2, xs 3, xs 4, xs 5, xs 6, xs 7, xs 8, xs 9, xs 10, xs 11⟩

structure State where
  x : Bank
  out : Bank
  zero : Bool
  carry : Word

def bit (a b : Word) : Word := if b + a < b then 1 else 0

def State.write (s : State) (d : Nat) (v : Word) := {s with x := put s.x d v}

def State.store (s : State) (j d : Nat) := {s with out := put s.out j (s.x d)}

def frame (s d : Totals) : Bank
  | 40 => d.sl
  | 41 => d.sh
  | 42 => d.m
  | 43 => s.wh
  | 44 => s.wl
  | 46 => s.ch
  | 47 => s.cl
  | _ => 0

def start (n : Lengths) (s d : Totals) (i : Word) : State :=
  ⟨fun
    | 8 => i
    | 9 => d.qh
    | 10 => d.ql
    | 12 => d.pl
    | 14 => d.ph
    | 15 => s.p
    | 19 => n.kind
    | 25 => d.wh
    | 26 => d.wl
    | 27 => d.ch
    | 28 => d.p
    | 30 => d.cl
    | _ => 0, fun _ => 0, false, 0⟩

def live (d : Totals) (x : Bank) : Totals :=
  ⟨d.m, d.sh, d.sl, x 27, x 30, x 25, x 26, x 28, x 9, x 10, x 14, x 12⟩

def byte (x : BitVec 8) : Word := BitVec.ofNat 64 x.toNat

-- The sf bit selects W or X. Mask first so a register whose only
-- set bits are above bit 31 takes the zero edge of CBZ W and CBNZ W.
def low32 (x : Word) : Word := BitVec.ofNat 64 (x.toNat % 2^32)

def cbOperand (w : Nat) (x : Word) : Word :=
  if w &&& 0x80000000 = 0 then low32 x else x

theorem cbByte (x : BitVec 8) : low32 (byte x) = byte x := by
  have bound := x.isLt
  unfold low32 byte
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show x.toNat < 2^32 by omega)]

theorem cbWidths (w : Nat) (x : Word) :
    cbOperand w x = 0 ↔ if w &&& 0x80000000 = 0 then x.toNat % 2^32 = 0 else x.toNat = 0 := by
  unfold cbOperand
  split
  · have bound : x.toNat % 2^32 < 2^64 := by omega
    rw [BitVec.toNat_eq, low32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rfl
  · rw [BitVec.toNat_eq]
    rfl

-- Same register value, opposite zero tests, with only sf changed.
example : cbOperand 0x35000da3 (2^32) = 0 ∧ cbOperand 0xb5000da3 (2^32) ≠ 0 := by decide

#print axioms cbByte
#print axioms cbWidths

-- Only the two byte loads, and six aligned double-word loads, all at X8.
def input (r : Row) (short : Bool) (a : Nat) : Option Word :=
  match short, a with
  | true, 13 => some (byte r.k)
  | true, 7 => some (byte r.f)
  | false, 20 => some r.s
  | false, 21 => some r.c
  | false, 22 => some r.w
  | false, 23 => some r.n
  | false, 24 => some r.ac
  | false, 5 => some r.af
  | _, _ => none

-- The W comparisons only consume byte loads or masked bytes. A W select
-- below consumes only 0/1 results. Other comparisons use the full X value.
def stepWord (fr : Bank) (r : Row) (s : State) (w : Nat) : Option State := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let imm := w / 1024 % 4096
  let op := w &&& 0xffe0fc00
  let x := s.x
  let u := x a
  let v := x b
  if op = 0xf8607800 || op = 0x38606800 then
    guard (b = 8)
    return s.write d (← input r (op == 0x38606800) a)
  if w &&& 0xffc003e0 = 0xf94003e0 then return s.write d (fr imm)
  let off := w / 32768 % 128
  let e := w / 1024 % 32
  if w &&& 0xffe003e0 = 0xa94003e0 then
    return (s.write d (fr off)).write e (fr (off + 1))
  if w &&& 0xffe003e0 = 0xa9000000 then
    return (s.store off d).store (off + 1) e
  if w &&& 0xffc003e0 = 0xf9000000 then return s.store imm d
  if w &&& 0x7fe00000 = 0x52800000 then return s.write d (BitVec.ofNat 64 (w / 32 % 65536))
  if op = 0xaa000000 && a = 31 then return s.write d v
  if w &&& 0xffc00000 = 0x91000000 then return s.write d (u + BitVec.ofNat 64 imm)
  if op = 0x8b000000 then return s.write d (u + v)
  if op = 0xcb000000 then return s.write d (u - v)
  if op = 0xab000000 then return {(s.write d (u + v)) with carry := bit u v, zero := u + v == 0}
  if op = 0x9a000000 then return s.write d (u + v + s.carry)
  if op = 0x9a803400 && a = b then return s.write d (u + s.carry)
  if op = 0x9a801400 && a = b then return s.write d (u + if s.zero then 1 else 0)
  if op = 0xeb000000 then
    let next := if d = 31 then s else s.write d (u - v)
    return {next with zero := u == v, carry := if v ≤ u then 1 else 0}
  if w &&& 0x7fc0001f = 0x7100001f then
    let k := BitVec.ofNat 64 imm
    return {s with zero := u == k, carry := if k ≤ u then 1 else 0}
  if op = 0xfa402000 || op = 0xfa400000 || op = 0xfa400800 then
    guard (d = 0)
    let rhs := if op = 0xfa400800 then BitVec.ofNat 64 b else v
    let cond := if op = 0xfa402000 then s.carry == 1 else s.zero
    return {s with zero := cond && u == rhs, carry := if cond && decide (rhs ≤ u) then 1 else 0}
  if w &&& 0xffff0000 = 0x12000000 && imm < 31 then
    return s.write d (BitVec.ofNat 64 (u.toNat % 2^(imm+1)))
  if w &&& 0xffffffe0 = 0x1a9f37e0 then return s.write d s.carry
  if (op = 0x1a800400 || op = 0x1a801400) && b = 31 then
    let cond := if op = 0x1a800400 then s.zero else !s.zero
    return s.write d (if cond then u else 1)
  if op = 0x1a800000 || op = 0x9a800000 then return s.write d (if s.zero then u else v)
  none

def block (fr : Bank) (r : Row) : List Nat → State → Option State
  | [], t => some t
  | w :: ws, t => (stepWord fr r t w).bind (block fr r ws)

abbrev Cont := State → Option Stop

-- A destination must match the actual displacement. A corrupt edge
-- cannot silently choose the nearest recognized continuation.
def fork (fr : Bank) (r : Row) (pc : Nat) (ws : List Nat) (target : Nat)
    (yes no : Cont) (s : State) : Option Stop := do
  let t ← block fr r ws.dropLast s
  let w ← ws.getLast?
  let here := pc + ws.length - 1
  let delta := w / 32 % 524288
  let dest := if delta < 262144 then here + delta else here + delta - 524288
  if w &&& 0xff00001f = 0x54000001 then
    guard (dest = target)
    if t.zero then no t else yes t
  else if w &&& 0xff00001f = 0x54000008 then
    guard (dest = target)
    if t.carry == 1 && !t.zero then yes t else no t
  else if w &&& 0xfffc0000 = 0x37000000 then
    guard (delta < 8192 ∧ here + delta = target)
    if (t.x (w%32)).toNat % 2 = 1 then yes t else no t
  else none

def go (fr : Bank) (r : Row) (pc : Nat) (ws : List Nat) (target : Nat)
    (next : Cont) (s : State) : Option Stop := do
  let w ← ws.getLast?
  guard (w >>> 25 = 10 ∧ pc + ws.length - 1 + w % 33554432 = target)
  next (← block fr r ws.dropLast s)

def run (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Option Stop :=
  let fr := frame s d
  let br := fork fr r
  let exitAt := go fr r
  let save : Cont := fun a => do
    let t ← block fr r stores a
    return .done ⟨ledger t.out, t.x 8, (t.x 1).toNat⟩
  let refuse := exitAt 908 failure 972 save
  let bad : Cont := fun a => (block fr r reason a).bind refuse
  let again : Cont := fun a => some (.loop .mixed (a.x 8) (live d a.x))
  let ok := br 836 accumulate 805 again (exitAt 853 success 972 save)
  let check := br 814 validate 906 bad ok
  let kind := br 811 known 904 (exitAt 904 unknown 908 refuse) check
  br 805 conservation 892 (exitAt 892 invalid 908 refuse) kind (start n s d i)

end NiuePay.A64.Residual
