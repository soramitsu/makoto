import Decode
import Spec

/-!
A fail-closed execution semantics for the batch function between its ABI
entry, loop head, and return. Machine addresses are disjoint objects plus
offsets. The argument and saved-register tags model arbitrary opaque values.
Byte registers are zero-extended; only operations preserving that fact use
the byte view. The model has no convention for reading an unknown value.
-/
namespace NiuePay.A64
open NiuePay.Batch

abbrev Result := Option (Exit Totals)

inductive Cell where
  | unknown
  | input (descriptor : Nat)
  | data (column : Nat)
  | totals
  | saved (register : Nat)
  | length (column : Nat)
  | index
  | literal (value : Nat)
  -- A conditional choice of verified byte-sized status codes.
  | status (value : Nat) (fits : value < 256)
  | word (value : Word)
  | byte (value : BitVec 8)
  -- Zero or one from CSET HS. Keep the producing sum symbolic until TBZ/TBNZ.
  | carryBit (sum : Nat)

abbrev Bank := Nat → Cell

def write (bank : Bank) (k : Nat) (x : Cell) : Bank :=
  fun j => if j == k then x else bank j

def empty : Bank := fun _ => .unknown

structure Context where
  lengths : Lengths
  initial : Totals
  -- Only a reached head supplies a row. The buffer address must still
  -- name that same index in a descriptor of the right element width.
  row : Option (Word × Row)

def lengthAt (n : Lengths) : Nat → Option Word
  | 0 => some n.kind
  | 1 => some n.scheduled
  | 2 => some n.collected
  | 3 => some n.waived
  | 4 => some n.count
  | 5 => some n.assessedCount
  | 6 => some n.assessedFee
  | 7 => some n.flags
  | _ => none

def scalar (c : Context) : Cell → Option Word
  | .length i => lengthAt c.lengths i
  | .index => c.row.map Prod.fst
  | .literal v => some (BitVec.ofNat 64 v)
  | .word v => some v
  | _ => none

def contents (t : Totals) : Bank
  | 0 => .word t.m
  | 8 => .word t.sh
  | 16 => .word t.sl
  | 24 => .word t.ch
  | 32 => .word t.cl
  | 40 => .word t.wh
  | 48 => .word t.wl
  | 56 => .word t.p
  | 64 => .word t.qh
  | 72 => .word t.ql
  | 80 => .word t.ph
  | 88 => .word t.pl
  | _ => .unknown

def totalsAt (c : Context) (bank : Bank) : Option Totals := do
  let read := fun k => scalar c (bank k)
  return ⟨← read 0, ← read 8, ← read 16, ← read 24, ← read 32, ← read 40,
          ← read 48, ← read 56, ← read 64, ← read 72, ← read 80, ← read 88⟩

def element (row : Row) : Bool → Nat → Option Cell
  | true, 0 => some (.byte row.k)
  | false, 1 => some (.word row.s)
  | false, 2 => some (.word row.c)
  | false, 3 => some (.word row.w)
  | false, 4 => some (.word row.n)
  | false, 5 => some (.word row.ac)
  | false, 6 => some (.word row.af)
  | true, 7 => some (.byte row.f)
  | _, _ => none

-- Only the supported observations of NZCV are available after each writer.
inductive Flags where
  | unset
  | compare (a b : Word)
  | compareByte (a b : BitVec 8)
  | add (a b : Word)
  | checked (a b x y : Word)
  | checkedByte (a b : Word) (x y : BitVec 8)
  | testCarry (sum : Nat)
  | carry (sum : Nat)

-- A layout fixes the SP adjustment, the loop cut, and the values kept
-- live at that cut. A different frame size cannot be substituted at exit.
inductive Layout where
  | original
  | carry
  | pay
  deriving BEq

def Layout.frameSize : Layout → Nat
  | .original | .pay => 112
  | .carry => 128

def headPC := 61
def carryHeadPC := 64
def payHeadPC := 53

def Layout.loopPC : Layout → Nat
  | .original => headPC
  | .carry => carryHeadPC
  | .pay => payHeadPC

structure CPU where
  layout : Layout := .original
  x : Bank
  stack : Bank := empty
  frame : Bool := false
  stores : Bank := empty
  stored : Bool := false
  flags : Flags := .unset

def abi : CPU where
  x := fun k =>
    if k == 0 then .totals
    else if k ≤ 7 then .input (k-1)
    else if 19 ≤ k && k ≤ 30 then .saved k
    else .unknown

def savedSlots : List (Nat × Nat) :=
  [(16,28), (24,27), (32,26), (40,25), (48,24), (56,23),
   (64,22), (72,21), (80,20), (88,19), (96,29), (104,30)]

def dataRegs : List (Nat × Nat) :=
  [(9,0), (2,1), (3,2), (4,3), (5,4), (6,5), (7,6), (24,7)]

def Layout.saved : Layout → List (Nat × Nat)
  | .original | .pay => savedSlots
  | .carry => savedSlots.map fun (offset, register) => (offset + 16, register)

def Layout.pointers : Layout → List (Nat × Nat)
  | .original | .pay => dataRegs
  | .carry => dataRegs.filter fun (_, column) => column != 5

def headFor (layout : Layout) (t : Totals) : CPU where
  layout := layout
  frame := true
  x := fun k => match k with
    | 0 => .totals
    | 1 => .literal 3
    | 22 => .index
    | 23 => .length 0
    | _ =>
      let limb := match layout, k with
        | .original, 19 | .carry, 16 | .pay, 16 => some t.m
        | _, 21 => some t.sh
        | .original, 16 | .carry, 20 | .pay, 20 => some t.sl
        | .original, 11 | .carry, 19 | .pay, 19 => some t.ch
        | .original, 15 | .carry, 17 | .pay, 17 => some t.cl
        | .pay, 10 => some t.wh
        | .original, 13 | .pay, 14 => some t.wl
        | .original, 12 | .carry, 8 | .pay, 8 => some t.p
        | .original, 17 | .carry, 13 | .pay, 13 => some t.qh
        | .original, 8 | .carry, 12 | .pay, 12 => some t.ql
        | .original, 10 | .carry, 14 => some t.pl
        | _, _ => none
      match limb with
      | some v => .word v
      | none => match layout.pointers.lookup k with
        | some j => .data j
        | none => .unknown
  stack := fun off => match layout, off with
    | .pay, 0 => .word t.ph
    | .pay, 8 => .word t.pl
    | .carry, 0 => .data 5
    | .original, 0 | .carry, 8 => .word t.wh
    | .carry, 16 => .word t.wl
    | .original, 8 | .carry, 24 => .word t.ph
    | _, _ => match layout.saved.lookup off with
      | some j => .saved j
      | none => .unknown

def head := headFor .original
def carryHead := headFor .carry
def payHead := headFor .pay

def saved (cell : Cell) (r : Nat) : Bool :=
  match cell with
  | .saved j => j == r
  | _ => false

-- Forget scratch registers, flags and the stale caller record only after
-- checking the invariant. The next segment starts with exactly these live
-- values in head. The old record cannot be used for a subsequent load.
def resume (c : Context) (s : CPU) : Result := do
  guard (s.frame && !s.stored)
  let .totals := s.x 0 | none
  let .literal 3 := s.x 1 | none
  let .length 0 := s.x 23 | none
  guard (s.layout.saved.all fun (off,r) => saved (s.stack off) r)
  guard (s.layout.pointers.all fun (r,j) => match s.x r with
    | .data k => k == j
    | _ => false)
  let r := fun k => scalar c (s.x k)
  let spill := fun k => scalar c (s.stack k)
  match s.layout with
  | .original =>
    return .more (← r 22) ⟨← r 19, ← r 21, ← r 16, ← r 11, ← r 15,
      ← spill 0, ← r 13, ← r 12, ← r 17, ← r 8, ← spill 8, ← r 10⟩
  | .pay =>
    return .more (← r 22) ⟨← r 16, ← r 21, ← r 20, ← r 19, ← r 17,
      ← r 10, ← r 14, ← r 8, ← r 13, ← r 12, ← spill 0, ← spill 8⟩
  | .carry =>
    let .data 5 := s.stack 0 | none
    return .more (← r 22) ⟨← r 16, ← r 21, ← r 20, ← r 19, ← r 17,
      ← spill 8, ← spill 16, ← r 8, ← r 13, ← r 12, ← spill 24, ← r 14⟩

def finish (c : Context) (s : CPU) : Result := do
  guard (!s.frame && s.layout.saved.all fun (_,r) => saved (s.x r) r)
  let status ← match s.x 1 with
    | .literal v => if v < 256 then some v else none
    | .status v _ => some v
    | _ => none
  let totals ← if s.stored then totalsAt c s.stores
    else if c.row.isNone then some c.initial else none
  return .ret ⟨totals, ← scalar c (s.x 0), status⟩

def load (c : Context) (s : CPU) (base off : Nat) : Option Cell := do
  let v ← if base == 31 then do
      guard (s.frame && off ≤ s.layout.frameSize && off % 8 == 0)
      pure (if off == s.layout.frameSize then .input 7 else s.stack off)
    else match s.x base with
      | .totals => do
        guard (c.row.isNone && !s.stored)
        pure (contents c.initial off)
      | .input j => match off with
        | 0 => some (.data j)
        | 8 => some (.length j)
        | _ => none
      | _ => none
  match v with
  | .unknown => none
  | _ => some v

def initialized : Cell → Bool
  | .unknown => false
  | _ => true

def store (s : CPU) (base off : Nat) (v : Cell) : Option CPU := do
  guard (initialized v)
  if base == 31 then
    guard (s.frame && off < s.layout.frameSize && off % 8 == 0)
    return {s with stack := write s.stack off v}
  else
    let .totals := s.x base | none
    guard (off < 96 && off % 8 == 0)
    let .unknown := s.stores off | none
    return {s with stores := write s.stores off v, stored := true}

def CPU.put (s : CPU) (d : Nat) (v : Cell) := {s with x := write s.x d v}

def frameChange (s : CPU) (layout : Layout) (enter : Bool) : Option CPU := do
  guard (s.layout.frameSize == layout.frameSize && s.frame != enter)
  return {s with frame := enter, stack := empty}

def transfer (c : Context) (s : CPU) : Instr → Option CPU
  | .enter => frameChange s .original true
  | .leave => frameChange s .original false
  | .enter128 => frameChange s .carry true
  | .leave128 => frameChange s .carry false
  | .memory true d a off => do return s.put d (← load c s a off)
  | .memory false d a off => store s a off (s.x d)
  | .pair true d e a off => do
    let u ← load c s a off
    let v ← load c s a (off+8)
    return (s.put d u).put e v
  | .pair false d e a off => do
    let m ← store s a off (s.x d)
    store m a (off+8) (s.x e)
  | .indexed narrow d a b => do
    let some (_,row) := c.row | none
    let .data j := s.x a | none
    let .index := s.x b | none
    return s.put d (← element row narrow j)
  | .mov d a => match s.x a with
    | .unknown => none
    | v => some (s.put d v)
  | .movImm d v => some (s.put d (.literal v))
  | .invert d a => do
    let x ← scalar c (s.x a)
    return s.put d (.word (~~~x))
  | .shift d a bits => do
    let x ← scalar c (s.x a)
    return s.put d (.word (x >>> bits))
  | .mask d a value => do
    let .byte x := s.x a | none
    return s.put d (.byte (x &&& (BitVec.ofNat 8 value)))
  | .add d a b => do
    let x ← scalar c (s.x a)
    let y ← scalar c (s.x b)
    return s.put d (.word (x + y))
  | .adds d a b => do
    let x ← scalar c (s.x a)
    let y ← scalar c (s.x b)
    return {s.put d (.word (x + y)) with flags := .add x y}
  | .adcsZero d a => do
    let .add x y := s.flags | none
    let hi ← scalar c (s.x a)
    let value := if y.toNat + x.toNat < 2^64 then hi else hi + 1
    let sum := hi.toNat + (if y.toNat + x.toNat < 2^64 then 0 else 1)
    return {s.put d (.word value) with flags := .carry sum}
  | .csetHs d => do
    let sum ← match s.flags with
      | .carry n => some n
      | .add x y => some (y.toNat + x.toNat)
      | _ => none
    return s.put d (.carryBit sum)
  | .inc d a => do
    let x ← scalar c (s.x a)
    return s.put d (.word (x + 1))
  | .cmp a b => do return {s with flags := .compare (← scalar c (s.x a)) (← scalar c (s.x b))}
  | .cmpByteImm a v => do
    let .byte x := s.x a | none
    guard (v < 256)
    return {s with flags := .compareByte x (BitVec.ofNat 8 v)}
  | .cmn a b => do return {s with flags := .add (← scalar c (s.x a)) (← scalar c (s.x b))}
  | .cmnOne a => do return {s with flags := .add (← scalar c (s.x a)) 1}
  | .ccmpLs a b => do
    let .compare x y := s.flags | none
    return {s with flags := .checked x y (← scalar c (s.x a)) (← scalar c (s.x b))}
  | .ccmpByteEq a v => do
    let .compare x y := s.flags | none
    let .byte z := s.x a | none
    return {s with flags := .checkedByte x y z (BitVec.ofNat 8 v)}
  | .csincZeroEq d a => do
    let .compare x y := s.flags | none
    let .literal v := s.x a | none
    if h : v < 256 then
      return s.put d (.status (if x = y then v else 1) (by split <;> omega))
    else none
  | .cincEq d a => do
    let .compare x y := s.flags | none
    let .literal v := s.x a | none
    if h : v + 1 < 256 then
      return s.put d (.status (if x = y then v + 1 else v) (by split <;> omega))
    else none
  | .tstOne a => do
    let .carryBit sum := s.x a | none
    return {s with flags := .testCarry sum}
  | .cselNe d a b => do
    let .testCarry sum := s.flags | none
    let .literal v := s.x a | none
    let .status w hw := s.x b | none
    if h : v < 256 then
      return s.put d (.status (if sum < 2^64 then w else v) (by split <;> assumption))
    else none
  | _ => none

def branch (flags : Flags) (cond : Cond) (taken fall : Result) : Result :=
  match flags, cond with
  | .compare x y, .ls => if x ≤ y then taken else fall
  | .add x y, .hs => if y.toNat + x.toNat < 2^64 then fall else taken
  | .add x y, .lo => if y.toNat + x.toNat < 2^64 then taken else fall
  | f, .eq | f, .ne =>
    let yes := match cond with | .eq => taken | _ => fall
    let no := match cond with | .eq => fall | _ => taken
    match f with
    | .compare x y => if x = y then yes else no
    | .compareByte x y => if x = y then yes else no
    | .add x y => if x + y = 0 then yes else no
    | .checked x y u v => if x ≤ y ∧ u = v then yes else no
    | .checkedByte x y u v => if x = y ∧ u = v then yes else no
    | .testCarry sum => if sum < 2^64 then yes else no
    | .unset | .carry _ => none
  | _, _ => none

def testBit (v : Cell) (bit : Nat) (zero one : Result) : Result :=
  match v with
  | .byte x => if x &&& (BitVec.ofNat 8 (2^bit)) = 0 then zero else one
  | .carryBit sum => if bit == 0 then (if sum < 2^64 then zero else one) else none
  | _ => none

/-- Bound one finite segment. A transfer to the head checks all live locations
before producing a new abstract state. No fuel is consumed by later iterations. -/
def run (code : Nat → Option Instr) (c : Context) : Nat → Nat → CPU → Result
  | 0, _, _ => none
  | fuel+1, pc, s =>
    let go := fun dest st => if dest == s.layout.loopPC then resume c st
                             else run code c fuel dest st
    match code pc with
    | none => none
    | some .ret => finish c s
    | some (.jump dest) => go dest s
    | some (.bCond cond dest) => branch s.flags cond (go dest s) (go (pc+1) s)
    | some (.cbz narrow nonzero a dest) => do
      let yes := if nonzero then pc+1 else dest
      let no := if nonzero then dest else pc+1
      if narrow then
        let .byte x := s.x a | none
        if x = 0 then go yes s else go no s
      else
        let x ← scalar c (s.x a)
        if x = 0 then go yes s else go no s
    | some (.tbz a bit dest) => testBit (s.x a) bit (go dest s) (go (pc+1) s)
    | some (.tbnz a bit dest) => testBit (s.x a) bit (go (pc+1) s) (go dest s)
    | some instruction => do
      let t ← transfer c s instruction
      go (pc+1) t

def fetch (words : List Nat) (pc : Nat) := words[pc]?.bind (decode pc)

def entryRun (words : List Nat) (n : Lengths) (t : Totals) : Result :=
  run (fetch words) ⟨n,t,none⟩ 182 0 abi

def iterationRun (words : List Nat) (n : Lengths) (i : Word) (t : Totals) (r : Row) : Result :=
  run (fetch words) ⟨n,t,some (i,r)⟩ 182 headPC (head t)

def carryEntryRun (words : List Nat) (n : Lengths) (t : Totals) : Result :=
  run (fetch words) ⟨n,t,none⟩ 179 0 {abi with layout := .carry}

def carryIterationRun (words : List Nat) (n : Lengths) (i : Word) (t : Totals) (r : Row) : Result :=
  run (fetch words) ⟨n,t,some (i,r)⟩ 179 carryHeadPC (carryHead t)

def payEntryRun (words : List Nat) (n : Lengths) (t : Totals) : Result :=
  run (fetch words) ⟨n,t,none⟩ 187 0 {abi with layout := .pay}

def payIterationRun (words : List Nat) (n : Lengths) (i : Word) (t : Totals) (r : Row) : Result :=
  run (fetch words) ⟨n,t,some (i,r)⟩ 187 payHeadPC (payHead t)

theorem payLiveRoundTrip (n : Lengths) (t : Totals) (i : Word) (r : Row) :
    resume ⟨n, t, some (i, r)⟩ (payHead t) = some (.more i t) := by rfl

theorem carryLiveRoundTrip (n : Lengths) (t : Totals) (i : Word) (r : Row) :
    resume ⟨n, t, some (i, r)⟩ (carryHead t) = some (.more i t) := by rfl

theorem liveRoundTrip (n : Lengths) (t : Totals) (i : Word) (r : Row) :
    resume ⟨n, t, some (i, r)⟩ (head t) = some (.more i t) := by rfl

theorem memoryRoundTrip (c : Context) (t : Totals) :
    totalsAt c (contents t) = some t := by rfl

def readWords : List Nat → Option (List Nat)
  | [] => some []
  | a :: b :: c :: d :: rest => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    let tail ← readWords rest
    return (a + 256*b + 65536*c + 16777216*d) :: tail
  | _ => none

/-- A failed read, decode or step leaves the corresponding phase stuck. -/
def machineFor (boot : List Nat → Lengths → Totals → Result)
    (loop : List Nat → Lengths → Word → Totals → Row → Result)
    (bytes : List Nat) (n : Lengths) (initial : Totals) (rows : List Row) :
    Machine Totals (Phase Totals) where
  next
    | .entry => ((readWords bytes).bind fun w => boot w n initial).map Exit.phase
    | .head i t => ((readWords bytes).bind fun w =>
        rows[i.toNat]?.bind fun r => loop w n i t r).map Exit.phase
    | .returned _ => none
  head h i t := h = .head i t
  observe
    | .returned out => some out
    | _ => none

theorem machineFor_eq (boot : List Nat → Lengths → Totals → Result)
    (loop : List Nat → Lengths → Word → Totals → Row → Result)
    {bytes words : List Nat} (h : readWords bytes = some words)
    (n : Lengths) (t : Totals) (rows : List Row)
    (init : Exit Totals) (advance : Word → Totals → Row → Exit Totals)
    (he : boot words n t = some init)
    (hi : ∀ i u r, loop words n i u r = some (advance i u r)) :
    machineFor boot loop bytes n t rows = batchMachine init advance rows := by
  unfold machineFor batchMachine
  rw [h]
  congr 1
  · funext phase
    cases phase with
    | entry => simp only [Option.bind, he]; rfl
    | head i u =>
      cases hrow : rows[i.toNat]? <;> simp [hrow, hi]
    | returned => rfl
  · funext phase
    cases phase <;> rfl

def decodedMachine := machineFor entryRun iterationRun
def payDecodedMachine := machineFor payEntryRun payIterationRun
def carryDecodedMachine := machineFor carryEntryRun carryIterationRun

theorem decodedMachine_eq {bytes words : List Nat} (h : readWords bytes = some words)
    (n : Lengths) (t : Totals) (rows : List Row)
    (init : Exit Totals) (advance : Word → Totals → Row → Exit Totals)
    (he : entryRun words n t = some init)
    (hi : ∀ i u r, iterationRun words n i u r = some (advance i u r)) :
    decodedMachine bytes n t rows = batchMachine init advance rows :=
  machineFor_eq entryRun iterationRun h n t rows init advance he hi

theorem carryDecodedMachine_eq {bytes words : List Nat} (h : readWords bytes = some words)
    (n : Lengths) (t : Totals) (rows : List Row)
    (init : Exit Totals) (advance : Word → Totals → Row → Exit Totals)
    (he : carryEntryRun words n t = some init)
    (hi : ∀ i u r, carryIterationRun words n i u r = some (advance i u r)) :
    carryDecodedMachine bytes n t rows = batchMachine init advance rows :=
  machineFor_eq carryEntryRun carryIterationRun h n t rows init advance he hi

end NiuePay.A64
