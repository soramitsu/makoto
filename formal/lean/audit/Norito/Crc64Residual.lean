import audit.Norito.Crc64Machine

/-! Machine instruction semantics for the four-, two- and one-lane merges and
the optional 16-byte word groups absorbed immediately after each merge. -/
namespace Norito.Crc64Machine.Residual
open Makoto.Crc64 Makoto.Crc64Fold

private def fld (w start bits : Nat) := (w >>> start) % (2^bits)

def coeff (count : Nat) : Word × Word :=
  if count = 4 then (0x6ae3efbb9dd441f3,0x081f6054a7842df4)
  else if count = 2 then (0x60095b008a9efa44,0x3be653a30fe1af51)
  else (0xe05dd497ca393ae4,0xdabe95afc7875f40)

def inputs (copy : Bool) (count : Nat) : List Nat :=
  if count = 4 then (lanes copy).take 8
  else if count = 2 then [16,1,if copy then 3 else 4,2] else [3,1]

def outputs (copy : Bool) (count : Nat) : List Nat :=
  if count = 4 then [16,1,if copy then 3 else 4,2]
  else if count = 2 then [3,1] else [1]

-- Within each of these basic blocks the integer registers contain constants,
-- buffer offsets and a remaining count. Only offsets relative to the given
-- disjoint valid ranges may be dereferenced. A decrement cannot precede
-- a whole block on any of the entered paths.
structure CPU where
  vec : State
  consts : Array (Option Word)
  src : Nat
  dst : Nat

private def initial (copy absorb : Bool) (count : Nat) : CPU := Id.run do
  let (l,h) := coeff count
  let xr := if count = 1 then (if copy then 14 else 13)
            else if count = 4 then (if copy then 15 else 14) else (if copy then 16 else 15)
  let vr := if count = 1 then 0 else if count = 4 then 17 else (if copy then 4 else 5)
  let v := ((List.range 32).map Expr.reg).toArray
  let g := Array.replicate 32 none
  let pre := absorb || count == 1
  return ⟨⟨if pre then v.set! vr (.lit (h ++ h)) else v, Array.replicate (if absorb then count else 0) none⟩,
          if pre then g.set! xr (some l) else g, 0, 0⟩

private def arithmetic (op : Nat) :=
  [0x0ee0e000,0x4ee0e000,0x6e201c00].contains (op &&& 0xffe0fc00)

private def step (copy absorb : Bool) (count : Nat) (s : CPU) (w : Nat) : Option CPU := do
  let rd := fld w 0 5
  let rn := fld w 5 5
  let base := w &&& 0xff800000
  if base == 0xd2800000 || base == 0xf2800000 then
    guard (!absorb && count > 1 && (if copy then rd == 15 || rd == 16 else rd == 14 || rd == 15))
    let shift := 16 * fld w 21 2
    let imm := fld w 5 16 <<< shift
    let old ← if base == 0xd2800000 then some 0 else s.consts[rd]!
    let v := old &&& ~~~(BitVec.ofNat 64 (65535 <<< shift)) ||| BitVec.ofNat 64 imm
    return {s with consts := s.consts.set! rd (some v)}
  if w &&& 0xfffffc00 == 0x9e670000 || w &&& 0xfffffc00 == 0x4e080c00 then
    let value ← s.consts[rn]!
    let k := if w &&& 0xfffffc00 == 0x9e670000 then value.setWidth 128 else value ++ value
    return {s with vec.vec := s.vec.vec.set! rd (.lit k)}
  if arithmetic w then return {s with vec := ← vecStep copy s.vec w}
  -- LDP Q,Q,[X],#32 or LDR/STR Q,[X],#16. Normalize the addressing mode
  -- only after checking the actual post-increment and live base register.
  let pairPost := w &&& 0xffff8000 == 0xacc10000
  let loadPost := w &&& 0xfffffc00 == 0x3cc10400
  let storePost := w &&& 0xfffffc00 == 0x3c810400
  if pairPost || loadPost || storePost then
    let norm := if pairPost then 0xad400000 + (w &&& 0x7fff)
                else (if loadPost then 0x3dc00000 else 0x3d800000) + (w &&& 0x3ff)
    guard (if storePost then rn == 11 && s.dst == 0 else rn == 10 && s.src == 0)
    let newVec ← vecStep copy s.vec norm
    if storePost then return {s with vec := newVec, dst := 16}
    return {s with vec := newVec, src := if pairPost then 32 else 16}
  -- These emitted kernels perform their remaining offset-mode accesses
  -- before updating either base pointer.
  guard (if rn == 10 then s.src == 0 else rn == 11 && s.dst == 0)
  return {s with vec := ← vecStep copy s.vec w}

-- Reassociation and reordering of the three XOR terms is immaterial.
private def add3 (a b c : Expr) := [Expr.eor a (.eor b c), Expr.eor (.eor a b) c]

private def shapes (count : Nat) (old input : Expr) : List Expr :=
  let (l,h) := coeff count
  let a := Expr.pmull false old (.lit (l.setWidth 128))
  let b := Expr.pmull true old (.lit (h ++ h))
  add3 a b input ++ add3 a input b ++ add3 b a input ++ add3 b input a ++ add3 input a b ++ add3 input b a

private theorem halves (h : Word) : hi (h ++ h) = h := by
  exact BitVec.extractLsb'_append_eq_left

theorem shapes_sound (count : Nat) (old input result : Expr) (valid : result ∈ shapes count old input)
    (regs src : Nat → Wide) :
    result.denote regs src =
      fold (lo (old.denote regs src)) (hi (old.denote regs src)) (coeff count).1 (coeff count).2 ^^^ input.denote regs src := by
  simp only [shapes, add3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with (((((h|h)|(h|h))|(h|h))|(h|h))|(h|h))|(h|h) <;>
    subst result <;> simp [Expr.denote, fold, lo, halves] <;> ac_rfl

private def keepCoeffs (s : CPU) (copy absorb : Bool) (count : Nat) : Bool := Id.run do
  let (l,h) := coeff count
  if absorb && count == 1 then
    return s.vec.vec[2]! == .lit (l.setWidth 128) && s.vec.vec[0]! == .lit (h ++ h)
  if !absorb && count > 1 then
    let xr := if count = 4 then (if copy then 15 else 14) else (if copy then 16 else 15)
    let vr := if count = 4 then 17 else (if copy then 4 else 5)
    return s.consts[xr]! == some l && s.vec.vec[vr]! == .lit (h ++ h)
  return true

def original (copy absorb : Bool) (count i : Nat) : Expr :=
  .reg (if absorb then outputs copy count else inputs copy count)[i]!

def operand (copy absorb : Bool) (count i : Nat) : Expr :=
  if absorb then .src i else .reg (inputs copy count)[i+count]!

private def slotOK (s : CPU) (copy absorb : Bool) (count : Nat) (pair : Nat × Nat) : Bool :=
  (shapes count (original copy absorb count pair.2) (operand copy absorb count pair.2)).contains
    (s.vec.vec[pair.1]!)

private def smask (s : CPU) (copy absorb : Bool) (count : Nat) : Bool :=
  (s.vec.writes.toList == ((List.range (if absorb then count else 0)).map fun i =>
    if copy then some (.src i) else none)) && keepCoeffs s copy absorb count &&
    ((outputs copy count).zipIdx.all (slotOK s copy absorb count))

/-- All instructions in a straight-line merge or absorption must execute
without an out-of-range access. The caller checks the scalar branch and
pointer suffix and supplies its actual post-indexed register advances. -/
def accepts (copy absorb : Bool) (count srcPost dstPost : Nat) (words : List Nat) : Bool :=
  match words.foldlM (step copy absorb count) (initial copy absorb count) with
  | none => false
  | some s => [1,2,4].contains count && s.src == srcPost && s.dst == dstPost && smask s copy absorb count

/-- Each accepted output lane agrees with the serial CRC64 bit recurrence,
for every source word and every input-register assignment. -/
theorem remainder_checked {copy absorb : Bool} {count ps pd : Nat} {ws : List Nat}
    (checked : accepts copy absorb count ps pd ws = true) (regs src : Nat → Wide)
    (i r : Nat) (slot : (r,i) ∈ (outputs copy count).zipIdx) :
    ∃ s, ws.foldlM (step copy absorb count) (initial copy absorb count) = some s ∧
      let old := (original copy absorb count i).denote regs src
      let chunk := (operand copy absorb count i).denote regs src
      let got := (s.vec.vec[r]!).denote regs src
      laneRemainder (lo got) (hi got) =
        advance (128*count) (laneRemainder (lo old) (hi old)) ^^^ laneRemainder (lo chunk) (hi chunk) := by
  unfold accepts at checked
  cases run : ws.foldlM (step copy absorb count) (initial copy absorb count) with
  | none => simp [run] at checked
  | some s =>
    rw [run] at checked
    refine ⟨s,rfl,?_⟩
    dsimp only
    simp only [smask, Bool.and_eq_true] at checked
    have cs := checked.1.1.1
    have good := List.all_eq_true.mp checked.2.2 _ slot
    have shape : s.vec.vec[r]! ∈ shapes count (original copy absorb count i) (operand copy absorb count i) := by
      simpa [slotOK] using good
    rw [shapes_sound _ _ _ _ shape]
    have valid : (count,(coeff count).1,(coeff count).2) ∈ hardwarePairs := by
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at cs
      rcases cs with h|h|h <;> subst count <;> decide
    exact fold_load_correct valid _ _ _

private def branch (pc target cond : Nat) :=
  0x54000000 + (((target + 2^19 - pc) % 2^19) <<< 5) + cond

/-- Read the residues from the actual output registers of a decoded
    4-, 2- or 1-lane block in the order used by the following block. -/
def decodedResidues (copy absorb : Bool) (count : Nat) (ws : List Nat) (regs src : Nat → Wide) :
    Option (List Word) := do
  let s ← ws.foldlM (step copy absorb count) (initial copy absorb count)
  return (List.range count).map fun i =>
    let v := (s.vec.vec[(outputs copy count)[i]!]!).denote regs src
    laneRemainder (lo v) (hi v)

theorem decodedResidues_correct {copy absorb : Bool} {count ps pd : Nat} {ws : List Nat}
    (accepted : accepts copy absorb count ps pd ws = true)
    (width : (outputs copy count).length = count) (regs src : Nat → Wide) :
    decodedResidues copy absorb count ws regs src = some ((List.range count).map fun i =>
      let old := (original copy absorb count i).denote regs src
      let chunk := (operand copy absorb count i).denote regs src
      blocks count (laneRemainder (lo old) (hi old)) ^^^ laneRemainder (lo chunk) (hi chunk)) := by
  cases hit : ws.foldlM (step copy absorb count) (initial copy absorb count) with
  | none => simp [accepts,hit] at accepted
  | some s =>
    rw [decodedResidues,hit]
    apply congrArg some
    apply List.map_congr_left
    intro i member
    have bound : i < (outputs copy count).length := by rw [width]; exact List.mem_range.mp member
    have slot : ((outputs copy count)[i]!,i) ∈ (outputs copy count).zipIdx := by
      simp [List.mk_mem_zipIdx_iff_getElem?,bound]
    obtain ⟨state,eval,law⟩ := remainder_checked accepted regs src i _ slot
    rw [hit] at eval
    obtain rfl := Option.some.inj eval
    exact law

private def addi (sub : Bool) (r imm : Nat) :=
  (if sub then 0xd1000000 else 0x91000000) + (imm <<< 10) + (r <<< 5) + r

private def cmpi (r imm : Nat) := 0xf100001f + (imm <<< 10) + (r <<< 5)

def skipEarlier (copy : Bool) : List Nat :=
  let n := if copy then 13 else 11
  let t := if copy then 15 else 14
  [0x14000000 + (if copy then 4 else 3), addi false 10 112] ++
    (if copy then [addi false 11 112] else []) ++ [0xaa0003e0 + (t <<< 16) + n]

/-- Forward displacement is measured from the first guard word. For the
one-lane backedge, displacement is relative to the start of its whole block. -/
def ctrl (copy absorb : Bool) (count datapc next : Nat) : List Nat :=
  let n := if copy then 13 else 11
  let t := if copy then 15 else 14
  if !absorb then
    if count = 4 then [cmpi n 63, branch 1 next 9]
    else if count = 2 then [0xf1000000 + (32 <<< 10) + (n <<< 5) + t, branch 1 next 3]
    else [cmpi n 16, branch 1 next 3]
  else if count = 1 then
    [addi true n 16, cmpi n 15, branch (datapc+2) 1 8]
  else if count = 2 then
    (if copy then [addi false 10 32, addi false 11 32] else []) ++ [0xaa0003e0 + (t <<< 16) + n]
  else
    [addi false 10 64] ++ (if copy then [addi false 11 64] else []) ++ [addi true n 64]

theorem scalar_guards (n : Nat) :
    (¬ n ≤ 63 ↔ 64 ≤ n) ∧ (¬ n < 32 ↔ 32 ≤ n) ∧ (¬ n < 16 ↔ 16 ≤ n) ∧
    (15 < n - 16 ↔ 32 ≤ n) := by omega

end Norito.Crc64Machine.Residual
