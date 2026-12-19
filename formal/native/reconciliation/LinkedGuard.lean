import LinkedClosure

/-!
Execute the adapter prefix directly from the linked words. A forward exit
is the instruction at index 34. Rejection executes the actual RET at 4 or
76 without touching SP. Only the LDRs used by the path read header bytes.
-/
namespace NiuePay.A64.Residual.Guard
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

abbrev Regs := Nat → Word

private def put (x : Regs) (d : Nat) (v : Word) : Regs :=
  fun r => if r == d then v else x r

private def target (pc w : Nat) : Option Nat :=
  let delta := w / 32 % 524288
  if delta < 262144 then some (pc + delta)
  else if 524288 - delta ≤ pc then some (pc - (524288 - delta)) else none

private def load (m : Memory) (p : Word) (off : Nat) :=
  little fun j => m (p + BitVec.ofNat 64 (off + j))

-- SUBS records the two unsigned operands consumed by the subsequent
-- HS, HI and NE tests. Destination 31 is CMP. CBNZ is X-form only.
def walk (words : List Nat) (m : Memory) :
    Nat → Nat → Regs → Option (Word × Word) → Option (Regs × Nat)
  | 0, _, _, _ => none
  | fuel+1, pc, x, flags => do
    if pc == 34 then return (x, pc)
    let w ← words[pc]?
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 65536 % 32
    let next := fun y => walk words m fuel (pc+1) y flags
    let jump := fun _ : Unit => (target pc w).bind fun q => walk words m fuel q x flags
    if w == 0xeb000000 + 65536*b + 32*a + d && a != 31 && b != 31 then
      let y := if d == 31 then x else put x d (x a - x b)
      walk words m fuel (pc+1) y (some (x a, x b))
    else if w / 0x1000000 == 0x54 && d < 16 then
      let (p,q) ← flags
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
    else if w / 0x400000 == 0xf9400000 / 0x400000 && a != 31 && d != 31 then
      let value ← load m (x a) (8 * (w / 1024 % 4096))
      next (put x d value)
    else if w == 0xd65f03c0 then return (x, pc)
    else none

def run (x : Regs) (m : Memory) := walk Mach.adapterWords m 35 0 x none

private def setup (x : Regs) : Regs :=
  let y := put x 9 (x 3 - x 2)
  let y := put y 8 (x 1)
  let y := put y 4 0
  let y := put y 1 7
  put y 10 ((x 3 - x 2) >>> 16)

def ready (x : Regs) (n : Word) : Regs :=
  let y := put (setup x) 10 n
  -- After loading the first length into X10, each remaining vector
  -- contributes one LDR into X11.
  (List.range 7).foldl (fun t _ => put t 11 n) y

private def lengthAt (m : Memory) (p : Word) (c : Nat) := load m p (24*c + 16)

private def reject (y : Regs) : Option (Regs × Nat) := some (put (put y 1 7) 0 0, 4)

private def test (m : Memory) (p k : Word) (c : Nat) (next : Regs → Option (Regs × Nat))
    (y : Regs) : Option (Regs × Nat) := do
  let v ← lengthAt m p c
  let y := put y 11 v
  if v = k then next y else reject y

private def lifted (x : Regs) (m : Memory) : Option (Regs × Nat) := do
  if x 2 ≤ x 3 then
    let y := setup x
    if (x 3 - x 2) >>> 16 = 0 then
      let k ← lengthAt m (x 1) 0
      let y := put y 10 k
      if x 3 ≤ k then
        let check := test m (x 1) k
        let last := fun t => some (t, 34)
        check 1 (check 2 (check 3 (check 4 (check 5 (check 6 (check 7 last)))))) y
      else return (put y 0 0, 76)
    else return (put y 0 0, 76)
  else reject (put x 9 (x 3 - x 2))

private theorem reduction (x : Regs) (m : Memory) : run x m = lifted x m := by
  rw [run, Fetch.endpoints.2.2.2.2.1]
  rfl

theorem registers (x : Regs) (n : Word) :
    ready x n 0 = x 0 ∧ ready x n 2 = x 2 ∧ ready x n 8 = x 1 ∧
    ready x n 9 = x 3 - x 2 ∧ ready x n 31 = x 31 ∧
    ready x n 29 = x 29 ∧ ready x n 30 = x 30 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


def Header (m : Memory) (p n : Word) :=
  ∀ c, c < 8 → ∀ i, i < 8 →
    m (p + BitVec.ofNat 64 (24*c + 16 + i)) = some (lane n i)

private theorem readLength {m : Memory} {p n : Word} (header : Header m p n)
    (c : Nat) (hc : c < 8) : lengthAt m p c = some n :=
  littleEndian _ n (header c hc)

private theorem narrow (v : Word) : v >>> 16 = 0 ↔ v.toNat ≤ 65535 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 65536 = 0 ↔ _
  omega

theorem pass (x : Regs) (m : Memory) (n : Word) (header : Header m (x 1) n)
    (ordered : x 2 ≤ x 3) (within : x 3 ≤ n) (small : (x 3 - x 2).toNat ≤ 65535) :
    run x m = some (ready x n, 34) := by
  rw [reduction]
  simp only [lifted, if_pos ordered, if_pos ((narrow _).mpr small), test,
    readLength header 0 (by decide), readLength header 1 (by decide),
    readLength header 2 (by decide), readLength header 3 (by decide),
    readLength header 4 (by decide), readLength header 5 (by decide),
    readLength header 6 (by decide), readLength header 7 (by decide),
    Option.bind_eq_bind, Option.bind_some, if_pos within, if_true]
  rfl

-- The closure issues ADD X0,SP,#0 and MOV X1,X20 and then writes
-- the low and high endpoints. The four inputs agree with its decoder.
def window (x : Regs) (lo hi : Word) : Regs
  | 0 => x 31
  | 1 => x 20
  | 2 => lo
  | 3 => hi
  | j => x j

private theorem windowPass (x : Regs) (m : Memory) (header : Header m (x 20) 1000000)
    {lo hi : Word} (ordered : lo ≤ hi) (within : hi ≤ 1000000)
    (small : (hi - lo).toNat ≤ 65535) :
    run (window x lo hi) m = some (ready (window x lo hi) 1000000, 34) := by
  refine pass (window x lo hi) m 1000000 header ?_ ?_ ?_
  · simpa only [window] using ordered
  · simpa only [window] using within
  · simpa only [window] using small

theorem measured (x : Regs) (m : Memory) (header : Header m (x 20) 1000000)
    (i : Nat) (index : i < 16) :
    let y := window x (Driver.blockStart i) (Driver.blockEnd i)
    run y m = some (ready y 1000000, 34) := by
  obtain ⟨lo, hi, _, size, _⟩ := Driver.schedule i index
  refine windowPass x m header (lo := Driver.blockStart i) (hi := Driver.blockEnd i) ?_ ?_ size
  · rw [BitVec.le_def]; omega
  · rw [BitVec.le_def]
    change _ ≤ 1000000
    omega

open CallerInput.A64
open CallerInput.A64.AdaptiveCaller (first panic)

-- Install the return address written by the closure BL before entering
-- the guard. The incoming SP and captured header stay in X31 and X20.
def entered (x : Regs) (c : ClosureCalls.Call) (slide : Word) :=
  window (put x 30 (slide + ClosureCalls.address first (c.site+1))) c.lo c.hi

theorem closure (x : Regs) (m : Memory) (header : Header m (x 20) 1000000)
    (slide : Word) :
    ∃ calls, ClosureCalls.decode Mach.closureWords first panic = some calls ∧
      calls.length = 16 ∧ ∀ c ∈ calls,
        let y := entered x c slide
        ClosureCalls.jump Mach.closureWords first slide c.site =
          some (slide + AdapterCall.start, y 30) ∧
        y 0 = c.setup x 0 ∧ y 1 = c.setup x 1 ∧ y 2 = c.setup x 2 ∧ y 3 = c.setup x 3 ∧
        run y m = some (ready y 1000000, 34) ∧ ready y 1000000 9 = c.expected := by
  have agrees := Fetch.endpoints.2.2.2.2.2.2.2
  obtain ⟨calls, decoded, count, jumps⟩ := (ClosureCalls.linked agrees slide).2
  have plan := ClosureCalls.ranges agrees
  rw [decoded, Option.map_some, Option.some.injEq] at plan
  have limit : CallerInput.Batch.measuredRanges.all (fun p => decide (p.2 ≤ 1000000)) = true :=
    by decide
  refine ⟨calls, decoded, count, ?_⟩
  intro c member
  have inPlan : c.range ∈ CallerInput.Batch.measuredRanges :=
    plan ▸ List.mem_map_of_mem member
  have bound : c.hi ≤ 1000000 := of_decide_eq_true (List.all_eq_true.mp limit _ inPlan)
  obtain ⟨ledger, columns, low, high, ordered, width, small⟩ :=
    ClosureCalls.arguments agrees decoded x c member
  rw [width] at small
  refine ⟨(jumps c member).2.2, ledger.symm, columns.symm, low.symm, high.symm, ?_, width.symm⟩
  exact windowPass (put x 30 (slide + ClosureCalls.address first (c.site+1))) m header
    (BitVec.le_of_lt ordered) bound small

def Valid (x : Regs) (n : Nat → Word) : Prop :=
  x 2 ≤ x 3 ∧ (x 3 - x 2).toNat ≤ 65535 ∧ x 3 ≤ n 0 ∧ ∀ c, c < 8 → n c = n 0

private def refused (x : Regs) (out : Option (Regs × Nat)) :=
  ∃ y pc, out = some (y, pc) ∧ (pc = 4 ∨ pc = 76) ∧
    y 0 = 0 ∧ y 1 = 7 ∧ y 29 = x 29 ∧ y 30 = x 30 ∧ y 31 = x 31

theorem rejection (x : Regs) (m : Memory) (n : Nat → Word)
    (header : ∀ c, c < 8 → ∀ i, i < 8 →
      m (x 1 + BitVec.ofNat 64 (24*c + 16 + i)) = some (lane (n c) i))
    (bad : ¬Valid x n) :
    ∃ y pc, run x m = some (y, pc) ∧ (pc = 4 ∨ pc = 76) ∧
      y 0 = 0 ∧ y 1 = 7 ∧ y 29 = x 29 ∧ y 30 = x 30 ∧ y 31 = x 31 := by
  change refused x (run x m)
  have rd (c : Nat) (h : c < 8) : lengthAt m (x 1) c = some (n c) :=
    littleEndian _ _ (header c h)
  simp only [reduction, lifted, narrow, test, rd 0 (by decide), rd 1 (by decide),
    rd 2 (by decide), rd 3 (by decide), rd 4 (by decide), rd 5 (by decide),
    rd 6 (by decide), rd 7 (by decide), Option.bind_eq_bind, Option.bind_some]
  repeat' split
  · apply False.elim
    apply bad
    refine ⟨by assumption, by assumption, by assumption, ?_⟩
    intro c hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;> rw [h] <;> first | assumption | rfl
  all_goals
    unfold refused
    first
    | exact ⟨_, _, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨_, _, rfl, Or.inr rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The two length-independent refusals must work even when no header
-- bytes are present. An empty, ordered range still checks the header.
example (x : Regs) :
    (run (window x 5 4) (fun _ => none)).map (fun (y,pc) => (y 0,y 1,pc)) =
      some (0,7,4) := by rw [reduction]; rfl

example (x : Regs) :
    (run (window x 0 65536) (fun _ => none)).map (fun (y,pc) => (y 0,y 1,pc)) =
      some (0,7,76) := by
  simp only [reduction, lifted, window, narrow, if_pos (show (0 : Word) ≤ 65536 by decide),
    if_neg (show ¬((65536 : Word) - 0).toNat ≤ 65535 by decide)]
  rfl

example (x : Regs) : run (window x 0 0) (fun _ => none) = none := by
  simp only [reduction, lifted, window, narrow, if_pos (show (0 : Word) ≤ 0 by decide),
    if_pos (show ((0 : Word) - 0).toNat ≤ 65535 by decide)]
  rfl

#print axioms registers
#print axioms pass
#print axioms measured
#print axioms closure
#print axioms rejection
end NiuePay.A64.Residual.Guard
