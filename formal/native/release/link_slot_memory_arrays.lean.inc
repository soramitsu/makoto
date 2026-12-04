import ArrayReadProgress
import ArrayWriteProgress
import SlotArguments

namespace ArrayStoreWindows
open Norito.Release Norito.Release.LinkSlotMemory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def indirect (w : Nat) : Option Nat :=
  match decodeWrite w with
  | some (.immediate b _ n) | some (.indexed b _ n) => if b != 29 && b != 31 then some n else none
  | _ => none

def sites (code : Array Nat) (pcs : List Nat) := pcs.filter fun pc => (code[pc]?.bind indirect).isSome

def oneByte (code : Array Nat) (pc : Nat) := code[pc]?.bind indirect == some 1

theorem census :
    sites ArrayWriteProgress.linked (List.range ArrayWriteProgress.linked.size) = WRITER_STATIC ∧
    sites ArrayReadProgress.linked (List.range ArrayReadProgress.linked.size) = READER_STATIC ∧
    ArrayWriteProgress.linked.all (fun w => (decodeWrite w).isSome) ∧
    ArrayReadProgress.linked.all (fun w => (decodeWrite w).isSome) := by decide +kernel

/-- Lift a bounded physical byte write through the ABI loan to all eight saved link bytes. -/
theorem saveOne {before after : Int → α} (base : BitVec 64) (n off : Nat) (top : Int)
    (mapped : base.toNat+n ≤ 2^64) (within : off<n)
    (sep : (base.toNat : Int)+n ≤ top-8 ∨ top ≤ base.toNat)
    (change : let addr : Int := (base+BitVec.ofNat 64 off).toNat
              writesWithin before after addr (addr+1)) : savedBytes before after top := by
  have small : off < 2^64 := by omega
  have addr : (base + BitVec.ofNat 64 off).toNat = base.toNat+off := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    apply Nat.mod_eq_of_lt; omega
  dsimp only at change
  rw [addr] at change
  apply inLoan change _ sep
  omega

section Writer
open ArrayWriteProgress

-- WRITER_STORES

def writeLive (a : Args) : State → Prop
  | .entry => True
  | .body i => fits a ∧ i < a.count.toNat
  | .spinning => False

inductive WriterReached (a : Args) : State → Prop where
  | entry : WriterReached a .entry
  | next (prev : WriterReached a s) (go : advance .direct a s = (arm,.next t)) : WriterReached a t

theorem writerInv (a : Args) (h : WriterReached a s) : writeLive a s := by
  induction h with
  | entry => trivial
  | @next s arm t _ go ih =>
    cases s with
    | entry =>
      simp only [advance] at go
      repeat' split at go
      all_goals cases go
      exact ⟨(guardBounds a).mp (by simp [admissible]; omega),by omega⟩
    | spinning => contradiction
    | body i =>
      obtain ⟨fits,live⟩ := ih
      have d := guardsTakeDirect _ _ _ (sliceBounds a i fits live).1
      by_cases last : i+1 = a.count.toNat
      · simp [advance,d,last] at go
      · simp [advance,d,last] at go
        rw [← go.2]
        exact ⟨fits,by omega⟩

def writePos (a : Args) : State → Nat | .body i => cursor a i | _ => 0

theorem allWriterTraces (arm : Arm) (p : Nat) :
    sites linked arm.trace = (writerStores arm p).map Prod.fst ∧
    (sites linked arm.trace).all (fun pc => WRITER_LIVE.contains pc && oneByte linked pc) := by
  cases arm with
  | begin_ l => cases l <;> constructor <;> rfl
  | item l last => cases l <;> cases last <;> constructor <;> rfl
  | _ => constructor <;> rfl

theorem excludedWriterSites (arm : Arm) :
    arm.trace.all (fun pc => !WRITER_DEAD.contains pc) := by
  cases arm with
  | begin_ l => cases l <;> decide +kernel
  | item l last => cases l <;> cases last <;> decide +kernel
  | _ => decide +kernel

def indexedByte (w : Nat) (regs : Nat → Word) : Option Word := do
  guard (w &&& 0xffe0fc00 == 0x38206800)
  let .indexed base index 1 ← decodeWrite w | none
  return regs base + regs index

theorem writerMutation (regs : Nat → Word) (capacity cursor : Word)
    (oldIndex : regs 15 = cursor) (newIndex : regs 8 = capacity)
    (mapped : (regs 11).toNat+capacity.toNat < 2^64) :
    indexedByte linked[41]! regs = some (regs 11 + cursor) ∧
    indexedByte MUTATED_WRITER regs = some (regs 11 + capacity) ∧
    (regs 11 + capacity).toNat = (regs 11).toNat+capacity.toNat := by
  rw [← oldIndex, ← newIndex]
  exact ⟨rfl,rfl,by rw [newIndex,BitVec.toNat_add,Nat.mod_eq_of_lt mapped]⟩

theorem writerBound (a : Args) (reachable : WriterReached a s)
    (eqn : advance .direct a s = (arm,r))
    (mem : (pc,off) ∈ writerStores arm (writePos a s)) : off < a.capacity.toNat := by
  have live := writerInv a reachable
  cases s with
  | spinning => contradiction
  | entry =>
    simp only [advance] at eqn
    repeat' split at eqn
    all_goals cases eqn <;> simp [writerStores] at mem
  | body i =>
    obtain ⟨fits,lt⟩ := live
    have room := (sliceBounds a i fits lt).1
    have d := guardsTakeDirect _ _ _ room
    simp [advance,d] at eqn
    split at eqn <;> cases eqn
    all_goals cases l : a.layout <;> simp [l,Layout.stride] at room <;>
      simp [l,writerStores,writePos] at mem <;> omega

theorem writerSaved (a : Args) (reachable : WriterReached a s)
    (eqn : advance .direct a s = (arm,r)) (mem : (pc,off) ∈ writerStores arm (writePos a s))
    (base : BitVec 64) (top : Int) (mapped : base.toNat+a.capacity.toNat ≤ 2^64)
    (sep : (base.toNat : Int)+a.capacity.toNat ≤ top-8 ∨ top ≤ base.toNat)
    (change : let addr : Int := (base+BitVec.ofNat 64 off).toNat
              writesWithin before after addr (addr+1)) : savedBytes before after top :=
  saveOne base _ _ top mapped (writerBound a reachable eqn mem) sep change

end Writer

section Reader
open ArrayReadProgress

/-- Effects of the reader words on X13 (the output pointer), X12 (the countdown)
    and indirect stores. X4 is the output slice descriptor on entry. -/
inductive Op | forget | count | base | store | dec | unknown deriving DecidableEq, Repr

def readerOp (w : Nat) : Option Op :=
  if w = 0xeb01004d || w = 0x9aca09ad then some .forget
  else if w = 0xf940048c then some .count
  else if w = 0xf940008d then some .base
  else if w = 0x380015ae then some .store
  else if w = 0xf100058c then some .dec
  else if SlotArguments.source w 13 = some (13,0) && SlotArguments.source w 12 = some (12,0) &&
          (indirect w).isNone then none
  else some .unknown

def ops (ws : Array Nat) (arm : Arm) := arm.indices.filterMap fun i =>
  match ws[i]? with | none => some Op.unknown | some w => readerOp w

def shape (a : Arm) (xs : List Op) : Bool :=
  if a.indices.head? == some 0 then
    if a.destination.isSome then xs == [.forget,.count,.forget,.base]
    else xs == [.forget] || xs == [.forget,.count,.forget]
  else if a.indices.head? == some 62 then xs == [.store,.dec] else xs == []

def readerTable (ws : Array Nat) := (arms .direct).all fun arm =>
  shape arm (ops ws arm) &&
  sites ws arm.indices == (if arm.indices.head? == some 62 then [63] else []) &&
  (sites ws arm.indices).all (oneByte ws)

theorem readerChecked : readerTable linked = true ∧
    (List.range 26).all (fun i => SlotArguments.source linked[i]! 4 == some (4,0)) := by decide +kernel

/-- Erasing the post-increment or using X14 as destination breaks the same linked row check. -/
theorem readerMutation : readerTable (linked.set! 63 0x390001ae) = false ∧
    readerTable (linked.set! 63 0x380015ce) = false := by decide +kernel

def trackOne (v : Option Nat) : Op → Option Nat
  | .forget | .unknown => none | .base => some 0 | .store => v.map (·+1) | _ => v

def track (initial : Option Nat) (xs : List Op) := xs.foldl trackOne initial

def pointerEffect (base old new_ : Word) : Op → Prop
  | .forget | .unknown => True | .base => new_ = base | .store => new_ = old+1 | _ => new_ = old

inductive PointerReplay (base : Word) : Word → List Op → Word → Prop where
  | nil : PointerReplay base v [] v
  | cons (word : pointerEffect base v w op) (tail : PointerReplay base w rest last) :
      PointerReplay base v (op::rest) last

def origin (base ptr : Word) (p : Option Nat) := ∀ i, p = some i → ptr = base+BitVec.ofNat 64 i

theorem pointerTrace (replay : PointerReplay base first xs last) (ok : origin base first p) :
    origin base last (track p xs) := by
  induction replay generalizing p with
  | nil => exact ok
  | @cons v w op rest last word tail ih =>
    apply ih
    intro i got
    cases op <;> simp [trackOne] at got <;> simp only [pointerEffect] at word
    case base => subst i; simpa using word
    case store =>
      obtain ⟨j,old,rfl⟩ := got
      rw [word,ok _ old,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    all_goals rw [word]; exact ok i got

/-- The pointer carried across rows is the offset from the descriptor's byte base. An unknown
    origin is sufficient until the native load of [X4,#0]. Each STRB uses its old X13. -/
inductive ReaderReached (a : Args) : State → Option Nat → Prop where
  | entry : ReaderReached a .entry none
  | next (prev : ReaderReached a s p) (go : step .direct a s = .next k t)
      (row : arm ∈ arms .direct) (start : arm.indices.head? = some s.pc)
      (finish : arm.destination = some t.pc) :
      ReaderReached a t (track p (ops linked arm))

def readLive (a : Args) (p : Option Nat) : State → Prop
  | .entry => True
  | .checkCopy _ r | .branchCopy _ r | .copyByte _ r _ =>
    ∃ i, p = some i ∧ i+r = a.count.toNat ∧ 0 < r
  | _ => p = some 0

theorem readerInv (a : Args) (hit : ReaderReached a s ptr) : readLive a ptr s := by
  induction hit with
  | entry => trivial
  | @next s p k t arm _ go row start finish ih =>
    have checked := List.all_eq_true.mp readerChecked.1 arm row
    have path := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [shape,start,finish,Option.isSome_some] at path
    cases s with
    | entry =>
      have reset : ops linked arm = [.forget,.count,.forget,.base] := by simpa [State.pc] using path
      rw [reset]
      simp only [step] at go
      repeat' split at go
      all_goals cases go <;> rfl
    | beginHeader pos =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      cases go; simpa [readLive,same,track] using ih
    | headerByte pos j acc =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      simp only [step] at go
      repeat' split at go
      all_goals cases go <;> simpa [readLive,same,track] using ih
    | compareHeader pos acc =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      simp only [step] at go
      split at go <;> try contradiction
      split at go <;> cases go <;> simpa [readLive,same,track] using ih
    | beginCopy =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      simp only [step] at go
      split at go <;> try contradiction
      cases go
      exact ⟨0,by simpa [same,track] using ih,by omega,by omega⟩
    | checkCopy off r =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      cases go; simpa [readLive,same,track] using ih
    | branchCopy off r =>
      have same : ops linked arm = [] := by simpa [State.pc] using path
      simp [step] at go
      split at go <;> cases go <;> simpa [readLive,same,track] using ih
    | copyByte off r addr =>
      have both : ops linked arm = [.store,.dec] := by simpa [State.pc] using path
      obtain ⟨i,rfl,sum,pos⟩ := ih
      have dec : subOne r = r-1 := by simp [subOne,show r ≠ 0 by omega]
      simp only [step,dec] at go
      split at go <;> try contradiction
      cases go
      exact ⟨i+1,by simp [both,track,trackOne],by omega,by omega⟩

theorem readerBound (a : Args) (hit : ReaderReached a s ptr) (row : arm ∈ arms .direct)
    (start : arm.indices.head? = some s.pc) (mem : pc ∈ sites linked arm.indices) :
    pc = 63 ∧ ∃ i, ptr = some i ∧ i < a.count.toNat := by
  have checked := List.all_eq_true.mp readerChecked.1 arm row
  have shape := eq_of_beq ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2)
  rw [shape,start] at mem
  have live := readerInv a hit
  cases s <;> simp [State.pc] at mem
  obtain ⟨i,ptr,sum,pos⟩ := live
  exact ⟨mem,i,ptr,by omega⟩

/-- Track both the physical pointer and its known offset, starting with an arbitrary X13. -/
inductive ReaderNative (a : Args) (base : Word) : State → Option Nat → Word → Prop where
  | entry : ReaderNative a base .entry none x13
  | next (prev : ReaderNative a base s p old)
      (go : step .direct a s = .next k t) (row : arm ∈ arms .direct)
      (start : arm.indices.head? = some s.pc) (finish : arm.destination = some t.pc)
      (run : PointerReplay base old (ops linked arm) nextPtr) :
      ReaderNative a base t (track p (ops linked arm)) nextPtr

theorem readerOrigin (a : Args) (hit : ReaderNative a base s ptr x13) :
    ReaderReached a s ptr ∧ origin base x13 ptr := by
  induction hit with
  | entry => exact ⟨.entry,by simp [origin]⟩
  | next _ go row start finish run ih =>
    exact ⟨.next ih.1 go row start finish,pointerTrace run ih.2⟩

theorem readerSaved (a : Args) (base : BitVec 64) (hit : ReaderNative a base s ptr x13) (row : arm ∈ arms .direct)
    (start : arm.indices.head? = some s.pc) (mem : pc ∈ sites linked arm.indices)
    (top : Int) (mapped : base.toNat+a.count.toNat ≤ 2^64)
    (sep : (base.toNat : Int)+a.count.toNat ≤ top-8 ∨ top ≤ base.toNat)
    (change : writesWithin before after x13.toNat ((x13.toNat : Int)+1)) : savedBytes before after top := by
  obtain ⟨reach,phys⟩ := readerOrigin a hit
  obtain ⟨_,i,at_,room⟩ := readerBound a reach row start mem
  rw [phys i at_] at change
  exact saveOne base _ i top mapped room sep change

end Reader

end ArrayStoreWindows
open Lean ArrayStoreWindows in
run_cmd do
  for n in [``census,``allWriterTraces,``excludedWriterSites,``writerMutation,``writerSaved,``readerSaved,``readerChecked,``readerMutation] do
    for a in ← collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
#print axioms ArrayStoreWindows.writerSaved
#print axioms ArrayStoreWindows.readerSaved
