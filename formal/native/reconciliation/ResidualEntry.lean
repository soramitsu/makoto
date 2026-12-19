import ResidualEntryCode

/-!
Scalar data projection from the linked entry to the three row cuts, the
first post-frame instruction 976 or the frameless return at 987. The
length loads use the typed descriptor values. Save/restore, data addresses
and the sample block are separate checks. The sample writes an arbitrary
word to X8, with all live scalar registers and spills preserved.
-/
namespace NiuePay.A64.Residual
open NiuePay.Batch Adaptive
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option autoImplicit false

namespace Entry
abbrev Words := Nat → Word

def put (bank : Words) (i : Nat) (v : Word) : Words :=
  fun j => if j = i then v else bank j

def opening (s : Totals) : Words
  | 0 => s.m
  | 1 => s.sh
  | 2 => s.sl
  | 3 => s.ch
  | 4 => s.cl
  | 5 => s.wh
  | 6 => s.wl
  | 7 => s.p
  | 8 => s.qh
  | 9 => s.ql
  | 10 => s.ph
  | 11 => s.pl
  | _ => 0

def length (n : Lengths) : Nat → Option Word
  | 1 => some n.kind
  | 2 => some n.scheduled
  | 3 => some n.collected
  | 4 => some n.waived
  | 5 => some n.count
  | 6 => some n.assessedCount
  | 7 => some n.assessedFee
  | 11 => some n.flags
  | _ => none

inductive Test where
  | cmp (lhs rhs : Word)
  | cmn (lhs rhs : Word)
  | unset

structure State where
  x : Words
  fr : Words
  out : Words
  test : Test
  carry : Word

def State.write (s : State) (d : Nat) (v : Word) := {s with x := put s.x d v}

def State.store (s : State) (base off d : Nat) : State :=
  if base = 0 then {s with out := put s.out off (s.x d)}
  else {s with fr := put s.fr off (s.x d)}

def overflow (u v : Word) : Word := if u + v < v then 1 else 0

def step (n : Lengths) (s : State) (w : Nat) : Option State := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let imm := w / 1024 % 4096
  let op := w &&& 0xffe0fc00
  let u := s.x a
  let v := s.x b
  if w &&& 0xfffffc00 = 0xf9400400 && a != 31 then
    return s.write d (← length n a)
  if w &&& 0xffc003e0 = 0xf94003e0 then return s.write d (s.fr imm)
  let off := w / 32768 % 128
  let e := w / 1024 % 32
  if w &&& 0xffe00000 = 0xa9400000 then
    guard ((a = 0 ∨ a = 31) ∧ d ≠ e)
    let mem := if a = 0 then s.out else s.fr
    return (s.write d (mem off)).write e (mem (off+1))
  if w &&& 0xffe00000 = 0xa9000000 then
    guard (a = 0 ∨ a = 31)
    return (s.store a off d).store a (off+1) e
  if w &&& 0xffc00000 = 0xf9000000 then
    guard (a = 0 ∨ a = 31)
    return s.store a imm d
  if w &&& 0x7fe00000 = 0x52800000 then
    return s.write d (BitVec.ofNat 64 (w / 32 % 65536))
  if op = 0xaa000000 && a = 31 then return s.write d v
  if op = 0xaa200000 && a = 31 then return s.write d (~~~v)
  if w &&& 0xffc0fc00 = 0xd340fc00 then return s.write d (u >>> (w / 65536 % 64))
  if op = 0xeb000000 && d = 31 then return {s with test := .cmp u v}
  if w &&& 0xffc0001f = 0xf100001f then return {s with test := .cmp u (BitVec.ofNat 64 imm)}
  if w &&& 0xffc0001f = 0xb140001f then
    return {s with test := .cmn u (BitVec.ofNat 64 (imm * 4096))}
  if op = 0x8b000000 then return s.write d (u + v)
  if op = 0xcb000000 then return s.write d (u - v)
  if op = 0xab000000 then
    return {(s.write d (u + v)) with carry := overflow u v, test := .unset}
  if op = 0x9a000000 then return s.write d (u + v + s.carry)
  if w &&& 0xffffffe0 = 0x1a9f37e0 then return s.write d s.carry
  none

def block (n : Lengths) : List Nat → State → Option State
  | [], s => some s
  | w :: ws, s => (step n s w).bind (block n ws)

abbrev Next := State → Option Stop

-- All branches in these blocks are forward. Check both the displacement
-- and the operation before using a continuation.
def jump (n : Lengths) (pc : Nat) (ws : List Nat) (target : Nat)
    (yes no : Next) (s : State) : Option Stop := do
  let t ← block n ws.dropLast s
  let w ← ws.getLast?
  let atPC := pc + ws.length - 1
  if w >>> 25 = 10 then
    guard (atPC + w % 33554432 = target)
    yes t
  else
    let delta := w / 32 % 524288
    guard (delta < 262144 ∧ atPC + delta = target)
    -- Match sf as well. Only X-form CBZ and CBNZ occur at entry.
    if w >>> 24 = 0xb4 then
      if t.x (w%32) = 0 then yes t else no t
    else if w >>> 24 = 0xb5 then
      if t.x (w%32) = 0 then no t else yes t
    else
      match w &&& 0xff00001f, t.test with
      | 0x54000001, .cmp a b => if a = b then no t else yes t
      | 0x54000008, .cmp a b => if b < a then yes t else no t
      | 0x54000002, .cmp a b => if b.toNat ≤ a.toNat then yes t else no t
      | 0x54000002, .cmn a b =>
        if b.toNat + a.toNat < 2^64 then no t else yes t
      | _, _ => none

def finish (t : State) : Option Stop :=
  let x := t.out
  some (.done ⟨⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11⟩,
    t.x 8, (t.x 1).toNat⟩)

def checked (t : State) : Option Stop :=
  let x := t.x
  some (.loop .checked (x 8)
    ⟨x 30, x 3, x 27, t.fr 46, t.fr 47, x 6, x 2, x 15, x 9, x 10, x 14, x 12⟩)

def fast (h : Head) (t : State) : Option Stop :=
  let x := t.x
  some (.loop h (x 8)
    ⟨t.fr 42, t.fr 41, t.fr 40, x 27, x 30, x 25, x 26, x 28, x 9, x 10, x 14, x 12⟩)

end Entry
open Entry

def entry (n : Lengths) (s : Totals) (changes : Word) : Option Stop :=
  let br := jump n
  let go := fun pc ws dst k => br pc ws dst k (fun _ => none)
  let seq := fun ws (k : Next) t => (block n ws t).bind k
  let save := seq w972 finish
  let slowZero := go 165 w165 970 (seq w970 save)
  let slow := br 82 w82 165 slowZero (seq w83 checked)
  let fastZero := go 76 w76 853 (go 853 w853 972 save)
  let regular := go 751 w751 761 (fast .regular)
  let sample : Next := fun t =>
    br 749 w749 799 (seq w799 (fast .mixed)) regular (t.write 8 changes)
  let select := br 70 w70 171 sample (br 75 w75 751 regular fastZero)
  let room := br 47 w47 82 slow <| br 58 w58 82 slow <| br 60 w60 82 slow <|
    br 62 w62 82 slow <| br 64 w64 82 slow <| br 66 w66 82 slow <| br 68 w68 82 slow select
  let shape := br 0 w0 987 finish <| br 6 w6 987 finish <| br 9 w9 987 finish <|
    br 12 w12 987 finish <| br 15 w15 987 finish <| br 18 w18 987 finish <|
    br 21 w21 987 finish <| br 36 w36 976 finish room
  shape ⟨fun _ => 0, fun _ => 0, opening s, .unset, 0⟩

end NiuePay.A64.Residual
