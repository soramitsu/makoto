import LinkSlotMemory
namespace Norito.Release.SlotArguments
open Norito.Native.Flow Norito.Release.LinkSlotMemory

abbrev Addr := BitVec 64
abbrev Regs := Nat → Addr
abbrev Roots := Nat → Int

/-- Register facts are affine offsets from an incoming argument or the incoming SP (root 31). -/
structure Fact where
  reg : Nat
  root : Nat
  offset : Int
  deriving DecidableEq, Repr

/-- Find the GPR source and signed increment. Unmodelled writes forget the register. -/
def source (w r : Nat) : Option (Nat × Int) := Id.run do
  if r ≥ 31 then return none
  let rd := bits w 0 5
  let rn := bits w 5 5
  let keep := some (r, (0 : Int))
  if w &&& 0xff800000 == 0x91000000 || w &&& 0xff800000 == 0xd1000000 then
    let imm : Int := bits w 10 12 * (if bits w 22 1 == 1 then 4096 else 1)
    return if r != rd then keep else some (rn, if bits w 30 1 == 1 then -imm else imm)
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then
    let rm := bits w 16 5
    return if r != rd then keep else if rm == 31 then none else some (rm,0)
  if w >>> 26 == 37 || w == 0xd63f0200 then return if 19 ≤ r && r ≤ 29 then keep else none
  if w == 0xd65f03c0 || w >>> 26 == 5 || w &&& 0xff000010 == 0x54000000 ||
      w &&& 0x7e000000 == 0x34000000 || w &&& 0x7e000000 == 0x36000000 then return keep
  -- A conditional compare updates flags and preserves the integer register file.
  if w &&& 0x3fe00410 == 0x3a400000 then return keep
  let group := bits w 25 4
  if [5,7,8,9,13,15].contains group then return if r == rd then none else keep
  let vector := bits w 26 1 == 1
  if w &&& 0x3a000000 == 0x28000000 then
    if rn == r && bits w 23 1 == 1 then return none
    if !vector && bits w 22 1 == 1 && (rd == r || bits w 10 5 == r) then return none
    return keep
  let cls := w &&& 0x3b000000
  if cls == 0x39000000 || cls == 0x38000000 then
    if cls == 0x38000000 && rn == r && bits w 10 1 == 1 then return none
    if !vector && bits w 22 2 != 0 && rd == r then return none
    return keep
  if cls == 0x18000000 then return if !vector && rd == r then none else keep
  if w &&& 0xffe0fc00 == 0x4d40cc00 then return keep
  return none

def supports (facts : List Fact) (w depth : Nat) (f : Fact) : Bool :=
  match source w f.reg with
  | none => false
  | some (src, inc) => if src == 31 then f.root == 31 && f.offset == -(depth : Int) + inc
    else facts.contains ⟨src, f.root, f.offset-inc⟩

def holds (roots : Roots) (regs : Regs) (facts : List Fact) :=
  ∀ f ∈ facts, regs f.reg = BitVec.ofInt 64 (roots f.root + f.offset)

def permits (top : Int) (a b : Regs) (w depth : Nat) :=
  ∀ r src inc, source w r = some (src,inc) →
    b r = (if src == 31 then BitVec.ofInt 64 (top - depth) else a src) + BitVec.ofInt 64 inc

theorem transfer {roots regs after known w depth f}
    (h : holds roots regs known) (machine : permits (roots 31) regs after w depth)
    (ok : supports known w depth f = true) :
    after f.reg = BitVec.ofInt 64 (roots f.root + f.offset) := by
  unfold supports at ok
  cases hs : source w f.reg with
  | none => simp [hs] at ok
  | some pair =>
    obtain ⟨r,k⟩ := pair
    have step := machine _ _ _ hs
    by_cases stack : r = 31
    · subst r
      simp only [hs, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ok
      rw [step,if_pos (by decide),← BitVec.ofInt_add,ok.1,ok.2]
      congr 1; omega
    · have inFacts : (⟨r, f.root, f.offset-k⟩ : Fact) ∈ known := by
        simpa [hs,stack,List.contains_iff_mem] using ok
      have v := h _ inFacts
      change regs r = BitVec.ofInt 64 (roots f.root + (f.offset-k)) at v
      have neq : (r == 31) = false := by simp [stack]
      rw [step,neq,if_neg (by decide),v,← BitVec.ofInt_add]
      congr 1; omega

structure Body where
  start : Nat
  finish : Nat
  code : List (Nat × Nat)
  depth : Nat → Nat
  facts : Nat → List Fact

def localOK (e : Env) (f : Body) (pair : Nat × Nat) : Bool :=
  let d := f.depth pair.1
  match eval e f.start f.finish pair.2 ⟨pair.1,d⟩ with
  | none => false
  | some edges => edges.all fun edge => match edge with
    | .localStep q => f.depth q.pc == q.depth &&
        (f.facts q.pc).all (supports (f.facts pair.1) pair.2 d)
    | _ => true

def entryOK (f : Body) : Bool := f.depth f.start == 0 &&
  (f.facts f.start).all (fun x => x.root == x.reg && x.offset == 0 && x.reg < 31)

inductive Run (e : Env) (f : Body) (roots : Roots) : Point → Regs → Prop where
  | entry (regs) (initial : ∀ r, regs r = BitVec.ofInt 64 (roots r)) : Run e f roots ⟨f.start,0⟩ regs
  | step (prior : Run e f roots ⟨p,d⟩ regs) (word : (p,w) ∈ f.code)
      (decode : eval e f.start f.finish w ⟨p,d⟩ = some edges) (edge : .localStep q ∈ edges)
      (reg : permits (roots 31) regs after w d) : Run e f roots q after

theorem invariant {e f roots q regs} (first : entryOK f = true)
    (all : f.code.all (localOK e f) = true) (h : Run e f roots q regs) :
    f.depth q.pc = q.depth ∧ holds roots regs (f.facts q.pc) := by
  induction h with
  | entry regs initial =>
    unfold entryOK at first
    obtain ⟨depth,facts⟩ := Bool.and_eq_true_iff.mp first
    refine ⟨eq_of_beq depth, ?_⟩
    intro x mem
    have fact := List.all_eq_true.mp facts x mem
    simp only [Bool.and_eq_true, beq_iff_eq] at fact
    simp [initial,fact.1.1,fact.1.2]
  | @step p d regs w edges q after prior word decode edge reg ih =>
    have checked := List.all_eq_true.mp all _ word
    unfold localOK at checked
    simp only [ih.1,decode,List.all_eq_true] at checked
    have nextFacts := Bool.and_eq_true_iff.mp (checked _ edge)
    exact ⟨eq_of_beq nextFacts.1, fun fact m => transfer ih.2 reg (List.all_eq_true.mp nextFacts.2 _ m)⟩

structure Site where
  pc : Nat
  word : Nat
  base : Nat
  offset : Int
  width : Nat
  root : Nat
  rootOffset : Int
  deriving DecidableEq, Repr

def siteOK (f : Body) (owns : Bool) (loanSize : Nat → Nat) (s : Site) :=
  f.code.contains (s.pc,s.word) &&
  (f.facts s.pc).contains ⟨s.base,s.root,s.rootOffset-s.offset⟩ &&
  decodeWrite s.word == some (.immediate s.base s.offset s.width) &&
  (if s.root == 31 then decide (s.rootOffset + s.width ≤ limit owns)
   else decide (0 ≤ s.rootOffset ∧ s.rootOffset + s.width ≤ loanSize s.root))

theorem effectiveAddress {e f roots d regs owns size s}
    (first : entryOK f = true) (all : f.code.all (localOK e f) = true)
    (h : Run e f roots ⟨s.pc,d⟩ regs) (ok : siteOK f owns size s = true) :
    regs s.base + BitVec.ofInt 64 s.offset = BitVec.ofInt 64 (roots s.root + s.rootOffset) ∧
    decodeWrite s.word = some (.immediate s.base s.offset s.width) ∧
    (if s.root == 31 then s.rootOffset + s.width ≤ limit owns
     else 0 ≤ s.rootOffset ∧ s.rootOffset + s.width ≤ size s.root) := by
  unfold siteOK at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨_,known⟩,decoded⟩,bound⟩ := ok
  have addr := (invariant first all h).2 _ known
  refine ⟨?_,decoded,?_⟩
  · change regs s.base = BitVec.ofInt 64 (roots s.root + (s.rootOffset-s.offset)) at addr
    rw [addr,← BitVec.ofInt_add]
    congr 1; omega
  · split at bound <;> rename_i b <;> simpa [b] using bound

/-- Lift a writable ABI loan or private-stack write to preservation of any ancestor's live
    return slot. An activation with a live slot reserves its own final eight bytes. -/
theorem loanBytes {a b : Int → α} {ptr extent off count top : Int}
    (change : writesWithin a b (ptr+off) (ptr+off+count)) (bounds : 0 ≤ off ∧ off+count ≤ extent)
    (separate : ptr+extent ≤ top-8 ∨ top ≤ ptr) : savedBytes a b top := by
  apply inLoan change _ separate
  omega

theorem checkedBytes {e f roots d regs owns size s top} {a b : Int → α}
    (first : entryOK f = true) (all : f.code.all (localOK e f) = true)
    (h : Run e f roots ⟨s.pc,d⟩ regs) (ok : siteOK f owns size s = true)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              writesWithin a b addr (addr+s.width))
    (privateStack : roots 31 + limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root + size s.root ≤ top-8 ∨ top ≤ roots s.root) :
    savedBytes a b top := by
  obtain ⟨address,_,bound⟩ := effectiveAddress first all h ok
  have physical : ((regs s.base + BitVec.ofInt 64 s.offset).toNat : Int) = roots s.root+s.rootOffset := by
    rw [address,BitVec.toNat_ofInt,Int.emod_eq_of_lt mapped.1 (by simpa using mapped.2)]
    exact Int.toNat_of_nonneg mapped.1
  dsimp only at effect
  rw [physical] at effect
  by_cases priv : s.root = 31
  · simp [priv] at bound
    rw [priv] at effect
    apply belowSlot effect
    omega
  · simp [priv] at bound
    exact loanBytes effect bound (separation priv)

end Norito.Release.SlotArguments
