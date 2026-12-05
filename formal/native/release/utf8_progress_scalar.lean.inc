import Std.Tactic

namespace Norito.Release.Utf8Scalar
set_option maxRecDepth 65536
set_option maxHeartbeats 0

inductive End where | empty | success | reject
  deriving DecidableEq, Repr

inductive Route where
  | fault
  | ret (result : End)
  | go (cost next alternative : Nat)
  deriving DecidableEq

/-- A live abstract state keeps the instruction index, X2 remaining bytes, X9
once CINC computes the suffix length, and X12 once MOV initializes its loop.
One index covers all bytes giving the same live counters. -/
def pack (pc rem need left : Nat) := ((pc*16+rem)*4+need)*4+left

def jump (pc w lo n : Nat) : Nat :=
  let field := (w >>> lo) % 2^n
  if field < 2^(n-1) then pc+field else if 2^n-field ≤ pc then pc-(2^n-field) else 2^64

def project (raw : Array Nat) (s : Nat) : Route := Id.run do
  let pc := s / 256
  let rem := s / 16 % 16
  let need := s / 4 % 4
  let left := s % 4
  let w := raw[pc]?.getD 0
  let following := raw[pc+1]?.getD 0
  let k := fun p => pack p rem need left
  let one := fun p => Route.go 1 p p
  -- The fused countdown and branch cost two real instructions. A borrow
  -- transfers directly to rejection. X2 is dead on that edge.
  if w == 0xeb090042 then
    if following &&& 0xff00001f != 0x54000003 then return .fault
    let q := if need ≤ rem then pack (pc+2) (rem-need) need left
      else pack (jump (pc+1) following 5 19) 0 need left
    return .go 2 q q
  if w == 0xf100058c then
    if following &&& 0xff00001f != 0x54000001 || left == 0 then return .fault
    let q := pack (if left==1 then pc+2 else jump (pc+1) following 5 19) rem need (left-1)
    return .go 2 q q
  if w == 0xd1000442 then
    if rem==0 then return .fault
    return one (pack (pc+1) (rem-1) need left)
  -- CINC takes one of both possible NZCV outcomes. W8=1 at the entry.
  if w == 0x9a889509 then return .go 1 (pack (pc+1) rem 1 left) (pack (pc+1) rem 2 left)
  if w == 0x9a899529 then
    if need≥3 then return .fault
    return .go 1 (k (pc+1)) (pack (pc+1) rem (need+1) left)
  if w == 0xaa0903ec then return one (pack (pc+1) rem need need)
  if w &&& 0xff00001f == 0xb4000002 then
    return one (k (if rem==0 then jump pc w 5 19 else pc+1))
  if w &&& 0xfc000000 == 0x14000000 then return one (k (jump pc w 0 26))
  if w &&& 0xff000010 == 0x54000000 then return .go 1 (k (pc+1)) (k (jump pc w 5 19))
  if w &&& 0xfff8001f == 0x36f80009 then return .go 1 (k (pc+1)) (k (jump pc w 5 14))
  if w == 0xd65f03c0 then
    if pc == 7 then return .ret .empty
    if pc == 127 then return .ret .success
    if pc == 131 then return .ret .reject
    return .fault
  -- Only these decoded instructions may fall through. They leave the live
  -- countdown registers unchanged, or write scratch X9 before CINC defines it.
  if [0x52800028,0x52800020,0xa9477bfd,0x910203ff,0x8b090021,0x38c01429,
      0x12001d2a,0x5103d549,0x3100cd3f,0x71037d5f,0x7103bd5f,0x3940002b,
      0x7103815f,0x7102817f,0x7103b55f,0x71027d7f,0x7103c15f,0x7102417f,
      0x7103d15f,0xaa0103ea,0x71023d7f,0x38c0154b,0x3101017f,0x52800000].contains w then
    return one (k (pc+1))
  return .fault

-- Eight-bit counters are insufficient for arbitrary future code changes.
-- Each potential uses ten bits, with zero reserved for unadmitted states.
def height (table : Array Nat) (s : Nat) :=
  ((table[s/256]?.getD 0) >>> (10*(s%256))) % 1024

def checkOne (code table : Array Nat) (s : Nat) : Bool :=
  let h := height table s
  if h==0 then true else match project code s with
  | .fault => false
  | .ret result => s/256 < 82 || decide (result ≠ .empty)
  | .go c i j => (0<c && 0<height table i && c+height table i≤h &&
                        0<height table j && c+height table j≤h) &&
                 (s/256 < 82 || (82 ≤ i/256 && 82 ≤ j/256))

def checkRow (code table : Array Nat) (row : Nat) :=
  if table[row]?.getD 0 == 0 then true else
    (List.range 256).all fun low => checkOne code table (row*256+low)

/-- Every selection of byte-dependent branches returns at a native RET,
charging the real instruction count, including the RET itself. -/
inductive Runs (code : Array Nat) (select : Nat → Bool) : Nat → Nat → End → Prop
  | stop {s r} : project code s = .ret r → Runs code select s 1 r
  | move {s c a b dt r} : project code s = .go c a b →
      Runs code select (if select s then a else b) dt r → Runs code select s (c+dt) r

theorem certificate_sound {code table : Array Nat} {s : Nat}
    (sound : ∀ s, 0 < height table s → checkOne code table s = true)
    (positive : 0 < height table s) (select : Nat → Bool) :
    ∃ dt r, Runs code select s dt r ∧ dt ≤ height table s ∧ (82 ≤ s/256 → r ≠ .empty) := by
  generalize hh : height table s = h
  induction h using Nat.strongRecOn generalizing s with
  | ind h ih =>
    have ok := sound s positive
    simp only [checkOne, beq_iff_eq, Nat.ne_of_gt positive, ↓reduceIte] at ok
    cases step : project code s with
    | fault => simp [step] at ok
    | ret r =>
      simp only [step,Bool.or_eq_true,decide_eq_true_eq] at ok
      exact ⟨1,r,.stop step,by omega,fun h => ok.resolve_left (by omega)⟩
    | go c a b =>
      simp only [step,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      let q := if select s then a else b
      have bound : 0 < height table q ∧ c+height table q ≤ h := by
        dsimp [q]; split <;> omega
      have inside : 82 ≤ s/256 → 82 ≤ q/256 := by
        intro h
        dsimp [q]; split <;> omega
      obtain ⟨dt,r,rest,max,noEmpty⟩ := ih (height table q) (by omega) bound.1 rfl
      exact ⟨c+dt,r,.move step rest,by omega,fun h => noEmpty (inside h)⟩

theorem all_rows {code table : Array Nat}
    (all : (List.range table.size).all (checkRow code table) = true) :
    ∀ s, 0 < height table s → checkOne code table s = true := by
  intro s pos
  have inside : s/256 < table.size := by
    by_cases h : s/256 < table.size
    · exact h
    · have invalid := Nat.le_of_not_gt h
      simp [height,Array.getElem?_eq_none invalid] at pos
  have row := List.all_eq_true.mp all (s/256) (List.mem_range.mpr inside)
  have nz : table[s/256]?.getD 0 ≠ 0 := by
    intro zero; simp [height,zero] at pos
  simp only [checkRow, beq_iff_eq, nz, ↓reduceIte] at row
  have one := List.all_eq_true.mp row (s%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : s/256*256 + s%256 = s := by omega
  simpa only [reconstruct] using one

end Norito.Release.Utf8Scalar
