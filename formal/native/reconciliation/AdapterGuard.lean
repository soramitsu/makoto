import AdapterExit

/-!
The adapter prefix tests the range and all eight lengths before allocating
a frame. Only the forward, short-enough path reads a length. The two ways
of returning early (words 2–4 and 75–76) must both produce zero and status
seven, with the incoming SP, FP and link intact. The accepted path stops at
the allocation instruction, where DescriptorMemory starts.
-/
namespace NiuePay.A64.AdapterGuard
open NiuePay.Batch ColumnMemory DescriptorMemory AdapterExit
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def guardWords : List Nat := [
  0xeb020069, 0x54000082, 0x528000e1, 0xd2800000, 0xd65f03c0,
  0xaa0103e8, 0xd2800004, 0x528000e1, 0xd350fd2a, 0xb500084a,
  0xf940090a, 0xeb0a007f, 0x540007e8, 0xf940150b, 0xeb0a017f,
  0x54fffe61, 0xf940210b, 0xeb0a017f, 0x54fffe01, 0xf9402d0b,
  0xeb0a017f, 0x54fffda1, 0xf940390b, 0xeb0a017f, 0x54fffd41,
  0xf940450b, 0xeb0a017f, 0x54fffce1, 0xf940510b, 0xeb0a017f,
  0x54fffc81, 0xf9405d0b, 0xeb0a017f, 0x54fffc21]

inductive Decision where
  | forward (registers : Regs)
  | ret (out : Return)

private def put (x : Regs) (k : Nat) (v : Word) : Regs :=
  fun r => if r == k then v else x r

private def target (pc w : Nat) : Option Nat :=
  let disp := w / 32 % 0x80000
  if disp < 0x40000 then some (pc + disp)
  else if 0x80000 - disp ≤ pc then some (pc - (0x80000 - disp)) else none

/-- Guard and rejection subset. SUBS records the operands used by HS, HI
or NE. Destination 31 is the CMP alias. The displacement is a signed
19-bit count of instructions. Word 34 hands off to the frame prologue. -/
def walk (words : List Nat) (m : Memory) :
    Nat → Nat → Regs → Option (Word × Word) → Option Decision
  | 0, _, _, _ => none
  | fuel+1, pc, x, flags => do
    if pc == 34 then return .forward x
    if pc == 75 then return .ret (← epilogue (returnWords.drop 3) x m)
    let w ← words[pc]?
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 65536 % 32
    let next := fun y => walk words m fuel (pc+1) y flags
    let jump := fun _ : Unit => (target pc w).bind (fun q => walk words m fuel q x flags)
    if w == 0xeb000000 + 65536*b + 32*a + d && a != 31 && b != 31 then
      let y := if d == 31 then x else put x d (x a - x b)
      walk words m fuel (pc+1) y (some (x a, x b))
    else if w / 0x1000000 == 0x54 && d < 16 then
      let (p, q) ← flags
      match d with
      | 1 => if p = q then next x else jump ()
      | 2 => if q ≤ p then jump () else next x
      | 8 => if p ≤ q then next x else jump ()
      | _ => none
    else if w / 0x1000000 == 0xb5 && d != 31 then
      if x d = 0 then next x else jump ()
    else if (w / 0x200000 == 0x52800000 / 0x200000 ||
             w / 0x200000 == 0xd2800000 / 0x200000) && d != 31 then
      next (put x d (BitVec.ofNat 64 (w / 32 % 65536)))
    else if w == 0xaa0003e0 + 65536*b + d && b != 31 && d != 31 then
      next (put x d (x b))
    else if w == 0xd350fd2a then next (put x 10 (x 9 >>> 16))
    else if w / 0x400000 == 0xf9400000 / 0x400000 && d != 31 then
      let v ← read64 m (offset (x a) (8 * (w / 1024 % 4096)))
      next (put x d v)
    else if w == 0xd65f03c0 then return .ret ⟨x 31, x 29, x 30, x 30, x 0, x 1⟩
    else none

def check (words : List Nat) (x : Regs) (m : Memory) := walk words m 35 0 x none

def rejected (x : Regs) : Decision := .ret ⟨x 31, x 29, x 30, x 30, 0, 7⟩

def input (x : Regs) := put x 8 (x 1)

def ready (x : Regs) (n : Lengths) : Regs :=
  let y := put x 9 (x 3 - x 2)
  let y := put y 8 (x 1)
  let y := put y 4 0
  let y := put y 1 7
  let y := put y 10 ((x 3 - x 2) >>> 16)
  let y := put y 10 n.kind
  let y := put y 11 n.scheduled
  let y := put y 11 n.collected
  let y := put y 11 n.waived
  let y := put y 11 n.count
  let y := put y 11 n.assessedCount
  let y := put y 11 n.assessedFee
  put y 11 n.flags

private def lifted (x : Regs) (m : Memory) : Option Decision := do
  if x 2 ≤ x 3 then
    if (x 3 - x 2) >>> 16 = 0 then
      let k ← read64 m (offset (x 1) 16)
      if x 3 ≤ k then
        let s ← read64 m (offset (x 1) 40)
        if s = k then
          let c ← read64 m (offset (x 1) 64)
          if c = k then
            let w ← read64 m (offset (x 1) 88)
            if w = k then
              let n ← read64 m (offset (x 1) 112)
              if n = k then
                let ac ← read64 m (offset (x 1) 136)
                if ac = k then
                  let af ← read64 m (offset (x 1) 160)
                  if af = k then
                    let f ← read64 m (offset (x 1) 184)
                    if f = k then return .forward (ready x ⟨k,s,c,w,n,ac,af,f⟩)
                    else return rejected x
                  else return rejected x
                else return rejected x
              else return rejected x
            else return rejected x
          else return rejected x
        else return rejected x
      else return rejected x
    else return rejected x
  else return rejected x

private theorem reduction (x : Regs) (m : Memory) :
    check guardWords x m = lifted x m := by rfl

variable {x y : Regs} {m mem : Memory} {b : Bases} {n : Lengths} {layout : Layout}
  {rows : List Row} {j : Word} {c : Nat}

private def answer (x : Regs) (n : Lengths) : Option Word → Option Decision
  | none => some (rejected x)
  | some _ => some (.forward (ready x n))

private theorem conditional (x : Regs) (n : Lengths) (p : Prop) [Decidable p]
    (a z : Option Word) :
    answer x n (if p then a else z) = if p then answer x n a else answer x n z := by
  split <;> rfl

/-- Eight little-endian length loads and the unsigned comparisons give
precisely the wrapper's range predicate. No frame or payload is required,
including when any length mismatch takes the backward branch to word 2. -/
theorem guardResult
    (lengths : ∀ c z, lengthAt n c = some z → ∀ i, i < 8 →
      m (offset (x 1) (24*c + 16 + i)) = some (lane z i)) :
    check guardWords x m = if validRange n (x 2) (x 3) then
      some (.forward (ready x n)) else some (rejected x) := by
  have read : ∀ c z, lengthAt n c = some z →
      read64 m (offset (x 1) (24*c + 16)) = some z := by
    intro col z found
    apply littleEndian
    intro i lt
    have pos : offset (offset (x 1) (24*col + 16)) i =
        offset (x 1) (24*col + 16 + i) := by
      simp [offset, BitVec.add_assoc, BitVec.ofNat_add]
    rw [pos, lengths col z found i lt]
  have same : check guardWords x m = answer x n (wrapper n (x 2) (x 3)) := by
    rw [reduction]
    simp only [lifted, wrapper, conditional, read 0 n.kind rfl, read 1 n.scheduled rfl,
      read 2 n.collected rfl, read 3 n.waived rfl, read 4 n.count rfl,
      read 5 n.assessedCount rfl, read 6 n.assessedFee rfl, read 7 n.flags rfl]
    rfl
  rw [same, wrapperGuard, conditional]
  rfl

/-- A successful guard supplies x8, x9, the original stack, and the exact
lower bound to the descriptor block. In particular the selected length
is derived from the guard instructions, with no separate count premise. -/
theorem launch (f : Frame x) (v : Columns (input x) m b n)
    (forward : check guardWords x m = some (.forward y)) :
    y = ready x n ∧ validRange n (x 2) (x 3) ∧ Frame y ∧ Columns y m b n ∧
    execute adapterWords y m = some (delivered y m b) := by
  rw [guardResult (x := x) (n := n) v.lengths] at forward
  split at forward
  · cases Option.some.inj forward
    have frame : Frame (ready x n) := ⟨f.room, f.aligned⟩
    have cols : Columns (ready x n) m b n :=
      ⟨v.fit, v.aligned, v.separate, v.data, v.lengths⟩
    exact ⟨rfl, by assumption, frame, cols, prepare frame cols⟩
  · cases forward

/-- From the incoming register bank, through all length checks and
descriptor writes, to an arbitrary reached indexed load. The row tags
and separation of local writes remain explicit callee assumptions. -/
theorem guardedTransfer (f : Frame x) (v : Columns (input x) m b n)
    (forward : check guardWords x m = some (.forward y))
    (backing : Backing m b n rows)
    (cols : ∀ c, c < 8 → (column b n c).separate (area x))
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites (delivered y m b).mem mem b n layout (x 0) (stack x))
    (lt : j.toNat < (x 3 - x 2).toNat) {r : Row}
    (row : (selection rows (x 2) (x 3))[j.toNat]? = some r)
    (ctx : Context) (s : CPU) (narrow : Bool) (dst ra rb : Nat)
    (atRow : ctx.row = some (j, r)) (data : s.x ra = .data c) (index : s.x rb = .index) :
    transfer ctx s (.indexed narrow dst ra rb) =
      (loadCell (delivered y m b) mem j narrow c).map (s.put dst) := by
  obtain ⟨rfl, good, frame, columns, ok⟩ := launch f v forward
  have guarded : (readLengths (ready x n) m).bind (fun lens => wrapper lens (x 2) (x 3)) =
      some (x 3 - x 2) := by
    rw [columns.read, Option.bind_some, wrapperGuard, if_pos good]
  exact adapterTransfer (hi := x 3) frame columns backing cols sep guarded ok writes lt row
    ctx s narrow dst ra rb atRow data index

/-- The same successful prefix can be followed by a callee RET with
either success or refusal. The ABI handoff and return to instruction 72
remain assumptions. The adapter restores the original caller's state. -/
theorem guardedReturn (f : Frame x) (v : Columns (input x) m b n)
    (forward : check guardWords x m = some (.forward y))
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites (delivered y m b).mem mem b n layout (x 0) (stack x))
    {ctx : Context} {s : CPU} {out : Outcome Totals} (ret : finish ctx s = some (.ret out))
    (z : Regs) (sp : z 31 = stack x) (count : scalar ctx (s.x 0) = some (z 0))
    (code : statusBits (s.x 1) = some (z 1)) :
    out.code < 256 ∧ epilogue returnWords z mem = some
      ⟨x 31, x 29, x 30, x 30, out.accepted, BitVec.ofNat 64 out.code⟩ := by
  obtain ⟨rfl, _, frame, columns, ok⟩ := launch f v forward
  exact adapterReturn frame columns ok sep writes ret z sp count code

namespace Controls

private def args (lo hi : Word) : Regs
  | 0 => 0x4200 | 1 => 0x1800 | 2 => lo | 3 => hi
  | 29 => 0x5000 | 30 => 0xaa10 | 31 => 0x4000 | _ => 123

private def equalLengths : Memory := fun p =>
  some (if p.toNat % 24 = 16 ∨ p.toNat % 24 = 17 then 0xff else 0)

private def count : Decision → Option Word
  | .forward y => some (y 9)
  | .ret _ => none

-- Both invalid ranges reject before the first memory read.
example : check guardWords (args 5 4) (fun _ => none) = some (rejected (args 5 4)) := by rfl
example : check guardWords (args 0 65536) (fun _ => none) =
    some (rejected (args 0 65536)) := by rfl
example : check guardWords (args 1 65536) equalLengths =
    some (rejected (args 1 65536)) := by rfl

-- Accept a full batch and an empty suffix, including the equality case
-- that B.NE in place of B.HS would reject.
example : (check guardWords (args 0 65535) equalLengths).bind count = some 65535 := by rfl
example : (check guardWords (args 65535 65535) equalLengths).bind count = some 0 := by rfl
example : check (guardWords.set 1 0x54000081) (args 65535 65535) equalLengths =
    some (rejected (args 65535 65535)) := by rfl

-- A changed high byte of the final flags length rejects. Missing
-- initialized data at that same address makes the execution fault.
example : check guardWords (args 0 65535)
    (fun p => if p == 0x18bf then some 1 else equalLengths p) =
      some (rejected (args 0 65535)) := by rfl
example : check guardWords (args 0 65535)
    (fun p => if p == 0x18bf then none else equalLengths p) = none := by rfl

end Controls

#print axioms guardResult
#print axioms guardedTransfer
#print axioms guardedReturn
end NiuePay.A64.AdapterGuard
