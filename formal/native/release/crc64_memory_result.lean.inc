import CrcEdgeRegs
import CrcLaneDecode

namespace CrcCopyResult
open Makoto.Crc64 Makoto.Crc64Fold Norito.Release.CrcCopy Norito.Release.CrcSlot CrcLanes
abbrev Byte := BitVec 8

def bytes (m : Mem) (src : Int) (n : Nat) : List Byte := (List.range n).map (fun i : Nat => m (src+i))
def checksum (data : List Byte) : Word := ~~~(data.foldl byteUpdate (~~~(0 : Word)))
def seed (p : List Byte) (r : Nat) := CrcEdgeRegs.register .long r 0 p
def tailReg (t : List Byte) (last : Word) := CrcEdgeRegs.register .tail t.length last t
def shortReg (b : List Byte) := CrcEdgeRegs.register .short b.length 0 b
def head (n : Nat) := CrcEdgeRegs.size .long (n%16)

/-- Every byte written by the entry save belongs to the private stack frame. -/
def saved (orig m : Mem) (stack stackSize : Int) := ∀ p, outside p stack stackSize → m p = orig p

def afterEdge (p : CrcScalarBytes.Phase) (r : Nat) (m : Mem) (src dst used : Int) :=
  writeAll m src dst used ((CrcScalarBytes.rows p true r).getD [])

inductive Vector (src dst : Int) (start : Nat) (firstState : St) (firstMem : Mem)
    (firstReg : Word) (pending : List Byte) : Nat → St → Mem → List Word → List Byte → Prop
  | entry : Vector src dst start firstState firstMem firstReg pending start firstState firstMem [firstReg] pending
  | step (prior : Vector src dst start firstState firstMem firstReg pending p s m live rest)
      (words : CrcBytes.code p = some (raw,io)) (count : CrcVector.body p = some (e,ops)) (h : Nat → Int)
      (tag : CrcLaneImage.block p = some (a,kids)) (permitted : next e s h ops ∈ kids)
      (regs : CrcLaneDecode.RegisterStep p a live rest live' rest') :
      Vector src dst start firstState firstMem firstReg pending (next e s h ops) (advance s h ops)
        (writeAll m src dst s.used io.writes) live' rest'

inductive Read (firstReg : Word) (pending : List Byte) : Nat → List Word → List Byte → Prop
  | entry : Read firstReg pending CrcLaneImage.readEntry [firstReg] pending
  | step (prior : Read firstReg pending p live rest)
      (tag : CrcLaneImage.block p = some (a,kids)) (edge : q ∈ kids) (regs : CrcLaneDecode.RegisterStep p a live rest live' rest') :
      Read firstReg pending q live' rest'

theorem vectorValue {src dst start s₀ m₀ v₀ bytes₀ p s m live rest}
    (trace : Vector src dst start s₀ m₀ v₀ bytes₀ p s m live rest) :
    value live rest = value [v₀] bytes₀ := by
  induction trace with
  | entry => rfl
  | step _ _ _ _ _ _ regs ih => exact (preserved (CrcLaneDecode.projection regs)).trans ih

theorem readValue {v₀ bytes₀ p live rest} (trace : Read v₀ bytes₀ p live rest) :
    value live rest = value [v₀] bytes₀ := by
  induction trace with
  | entry => rfl
  | step _ _ _ regs ih => exact (preserved (CrcLaneDecode.projection regs)).trans ih

theorem vectorWrites {orig src dst n stack stackSize s₀ m₀ v₀ bytes₀ p s m live rest}
    (trace : Vector src dst CrcLaneImage.copyEntry s₀ m₀ v₀ bytes₀ p s m live rest)
    (start : CrcBytes.Run orig src dst n stack stackSize CrcLaneImage.copyEntry s₀ m₀) :
    CrcBytes.Run orig src dst n stack stackSize p s m := by
  induction trace with
  | entry => exact start
  | step _ w count h _ _ _ ih => exact .step ih w count h

def vectorStart (n : Nat) (tmp flag : Int) : St := ⟨head n, (n : Int)-head n, tmp, flag⟩

/-- Register and memory effects at a normal helper return. The byte argument
    of each phase is carried along the same instruction-block trace as stores. -/
inductive Run (orig : Mem) (src : Int) (dest : Option Int) (n : Nat) (stack stackSize : Int) :
    Word → Mem → Prop
  | shortCopy (dst : Int) (mode : dest = some dst) (m : Mem) (save : saved orig m stack stackSize)
      (small : n < 16) :
      Run orig src dest n stack stackSize (shortReg (bytes orig src n)) (afterEdge .short n m src dst 0)
  | shortRead (mode : dest = none) (m : Mem) (save : saved orig m stack stackSize) (small : n < 16) :
      Run orig src dest n stack stackSize (shortReg (bytes orig src n)) m
  | longCopy (dst : Int) (mode : dest = some dst) (m : Mem) (save : saved orig m stack stackSize)
      (large : 16 ≤ n) (valid : n ≤ 2^64-1) (tmp flag : Int)
      (trace : Vector src dst CrcLaneImage.copyEntry (vectorStart n tmp flag) (afterEdge .long (n%16) m src dst 0)
        (seed ((bytes orig src n).take (head n)) (n%16)) ((bytes orig src n).drop (head n))
        CrcLaneImage.copyExit state final [last] suffix)
      (barrett : CrcLaneDecode.Finish CrcLaneImage.copyExit last x8)
      (tailCount : state.left = suffix.length) :
      Run orig src dest n stack stackSize (tailReg suffix x8) (afterEdge .tail suffix.length final src dst state.used)
  | longRead (mode : dest = none) (m : Mem) (save : saved orig m stack stackSize) (large : 16 ≤ n)
      (trace : Read (seed ((bytes orig src n).take (head n)) (n%16)) ((bytes orig src n).drop (head n))
        CrcLaneImage.readExit [last] suffix) (barrett : CrcLaneDecode.Finish CrcLaneImage.readExit last x8) (tailCount : suffix.length < 16) :
      Run orig src dest n stack stackSize (tailReg suffix x8) m

def writes (orig final : Mem) (src : Int) (dest : Option Int) (n : Nat) (stack stackSize : Int) : Prop :=
  match dest with
  | none => saved orig final stack stackSize
  | some dst => Good orig final src dst n stack stackSize n

private theorem shortValue (xs : List Byte) (small : xs.length < 16) : shortReg xs = checksum xs := by
  exact CrcEdgeRegs.result .short ⟨xs.length,small⟩ 0 xs (by rfl)

private theorem headBound (n : Nat) : head n ≤ 16 := by
  unfold head CrcEdgeRegs.size
  split <;> omega

private theorem resultValue (xs : List Byte) (n : Nat) (len : xs.length = n) (large : 16 ≤ n)
    (last : Word) (suffix : List Byte) (small : suffix.length < 16)
    (v : value [last] suffix = value [seed (xs.take (head n)) (n%16)] (xs.drop (head n))) :
    tailReg suffix last = checksum xs := by
  have pre : (xs.take (head n)).length = head n := by simp [len, Nat.min_eq_left (Nat.le_trans (headBound n) large)]
  have tail := CrcEdgeRegs.result .tail ⟨suffix.length,small⟩ last suffix (by rfl)
  have first := CrcEdgeRegs.result .long ⟨n%16,by omega⟩ 0 (xs.take (head n)) pre
  simp only [value,single,seed] at v
  rw [first] at v
  simp only [reduceCtorEq, ↓reduceIte] at v tail
  rw [tailReg, tail, v, ← List.foldl_append, List.take_append_drop]
  rfl

private theorem startGood {orig m src dst n stack stackSize}
    (save : saved orig m stack stackSize) (apartStack : src+n ≤ stack ∨ stack+stackSize ≤ src) :
    Good orig m src dst n stack stackSize 0 := by
  constructor
  · intro i lo hi
    apply save; unfold outside; omega
  · intro i lo hi; omega
  · intro p _ h; exact save p h

private theorem edgeGood {orig m src dst n stack stackSize used p r}
    (good : Good orig m src dst n stack stackSize used) (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (positive : 0 ≤ used) (small : r < 16) (bound : used+CrcScalarBytes.width p r ≤ n) :
    Good orig (afterEdge p r m src dst used) src dst n stack stackSize (used+CrcScalarBytes.width p r) := by
  have qualified := CrcScalarBytes.complete p true ⟨r,small⟩
  cases hit : CrcScalarBytes.rows p true r with
  | none => simp [hit] at qualified
  | some rs => simpa [afterEdge,hit] using CrcScalarBytes.copied good apart positive hit small bound

private theorem tailGood {orig m src dst n stack stackSize} {s : St} {suffix : List Byte}
    (count : s.left = suffix.length) (small : s.left < 16) (total : s.used+s.left=n)
    (initial : Good orig m src dst n stack stackSize s.used) (positive : 0 ≤ s.used)
    (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    Good orig (afterEdge .tail suffix.length m src dst s.used) src dst n stack stackSize n := by
  have ok := edgeGood (p := .tail) (r := suffix.length) initial apart positive (by omega)
    (by simp [CrcScalarBytes.width]; omega)
  exact weaken ok (by simp [CrcScalarBytes.width]; omega)

theorem returned {orig src dest n stack stackSize ret final}
    (run : Run orig src dest n stack stackSize ret final)
    (sourceStack : src+n ≤ stack ∨ stack+stackSize ≤ src)
    (loans : ∀ dst, dest = some dst → src+n ≤ dst ∨ dst+n ≤ src) :
    ret = checksum (bytes orig src n) ∧ writes orig final src dest n stack stackSize := by
  have len : (bytes orig src n).length = n := by simp [bytes]
  cases run with
  | shortRead mode m save small => exact ⟨shortValue _ (by rw [len]; exact small),by simpa [writes,mode] using save⟩
  | shortCopy dst mode m save small =>
    refine ⟨shortValue _ (by rw [len]; exact small),?_⟩
    have result := edgeGood (p := .short) (startGood (dst := dst) save sourceStack) (loans dst mode)
      (by omega) small (by simp [CrcScalarBytes.width])
    simpa [writes,mode,CrcScalarBytes.width] using result
  | longRead mode m save large trace barrett small =>
    rw [CrcLaneDecode.finalRegister barrett]
    exact ⟨resultValue _ _ len large _ _ small (readValue trace),by simpa [writes,mode] using save⟩
  | longCopy dst mode m save large valid tmp flag trace barrett count =>
    rw [CrcLaneDecode.finalRegister barrett]
    have apart := loans dst mode
    have hb := headBound n
    have pre := edgeGood (p := .long) (r := n%16) (startGood (dst := dst) save sourceStack) apart
      (by omega) (by omega) (by simp [CrcScalarBytes.width]; omega)
    have counts : CrcVector.Run n CrcLaneImage.copyEntry (vectorStart n tmp flag) := by
      apply CrcVector.Run.entry
      · simp [limit]; omega
      · omega
    have initial := CrcBytes.Run.entry _ _ counts (weaken pre (by simp [vectorStart,CrcScalarBytes.width]; omega))
    obtain ⟨good,lo,hi,total⟩ := CrcBytes.exit (vectorWrites trace initial) apart
    have nonneg := (CrcVector.invariant (CrcBytes.invariant (vectorWrites trace initial) apart).1).1
    refine ⟨resultValue _ _ len large _ _ (by omega) (vectorValue trace),?_⟩
    simpa [writes,mode] using tailGood count hi total good nonneg apart

#print axioms returned
end CrcCopyResult
