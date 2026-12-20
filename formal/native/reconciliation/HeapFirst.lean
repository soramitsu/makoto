import HeapFirstData
import HeapObserved
import HeapABI
import RetailDecode

/-! The first retail instruction and the associated register heap change.
The records give pre- and post-instruction snapshots. The frame result
allows separate write logs on each side of the resize. It does not
infer a log of transient GMP activity from the endpoint observations. -/
namespace NiuePay.HeapFirst
open HeapFirstData HeapSafety HeapLayout HeapProvenance HeapAccess
open HeapObserved (atSample samples layout)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

def bits (data offset width : Nat) := (data >>> (8*offset)) % 2^(8*width)

def pc := bits opening 16 8
def sp := bits opening 272 8
def word := bits record 8 4
def nextPC := bits record 0 8
def nextSP := bits record 29 8

theorem packet :
    bits opening 0 8 = 0x5341494c ∧ bits opening 8 8 = 0 ∧
    pc = 0x100177628 ∧ sp = 0x30ffff5b0 ∧ word = 0xd10083ff ∧
    bits record 12 4 = 0x0100000c ∧ bits record 16 12 = 0x000102032021222324252627 ∧
    bits record 28 1 = 31 ∧ record < 2^(8*37) ∧ nextPC = pc+4 ∧ nextSP+32 = sp := by decide

/-- The decoder's SUB SP, SP, #32 is independent of the other inputs. -/
theorem instruction (regs : RetailDecode.Registers) (mem : RetailDecode.Memory)
    (entry : regs 31 = sp) :
    RetailDecode.execute regs mem pc word = some ⟨nextPC,[(31,nextSP)],none⟩ := by
  change some (RetailDecode.Effect.mk nextPC
    [(31,(RetailDecode.arithmetic 64 (regs 31) 32 1 true).1)] none) = _
  rw [entry]
  decide

def old := atSample 0
def new := atSample 1
def small := row old 1877
def grown := row new 1878
def counter := row new 1432

theorem change :
    old ≠ new ∧ old.high < new.high ∧
    (small.owner,small.kind,small.parent,small.id,small.base,small.size) =
      (1319,3,1320,61940,cycleAddress,8) ∧
    (grown.owner,grown.kind,grown.parent,grown.id,grown.base,grown.size) =
      (1319,3,1320,76253,cycleAddress,16) ∧
    (counter.owner,counter.kind,counter.parent,counter.id,counter.base,counter.size) =
      (853,3,1432,76246,countAddress,8) := by
  have advances : old.high < new.high := by decide
  exact ⟨fun eq => (Nat.ne_of_lt advances) (congrArg Table.high eq),advances,by decide⟩

/-- Every whole 8-byte slot, including the rejection direction. -/
theorem capacity {t : Table} (ok : accept t = true) {r : Region} (mem : r ∈ regions t)
    (i : Nat) :
    redeem (regions t) r.owner r.id (r.base+i*8) 8 = some (r.base+i*8) ↔ i < r.size / 8 := by
  obtain ⟨start,extent⟩ := reserved ok mem
  constructor
  · intro hit
    obtain ⟨_,y,hy,same,_,inside⟩ := redeemed.mp hit
    rw [(valid ok).identity _ hy _ mem same] at inside
    unfold Inside at inside
    omega
  · intro within
    refine redeemed.mpr ⟨rfl,r,mem,rfl,rfl,?_⟩
    unfold Inside
    omega

def slot (t : Table) (id i : Nat) : Prop :=
  redeem (regions t) 1319 id (cycleAddress+i*8) 8 = some (cycleAddress+i*8)

theorem before (i : Nat) : slot old 61940 i ↔ i < 1 :=
  capacity (t := old) (r := small) (layout (by decide)) (membership.mpr ⟨1877,by decide,rfl⟩) i

theorem after (i : Nat) : slot new 76253 i ↔ i < 2 :=
  capacity (t := new) (r := grown) (layout (by decide)) (membership.mpr ⟨1878,by decide,rfl⟩) i

theorem refresh (p width : Nat) :
    redeem (regions old) 1319 76253 p width = none ∧
    redeem (regions old) 853 76246 p width = none ∧
    redeem (regions new) 853 76246 countAddress 8 = some countAddress := by
  have initial : accept old = true := layout (by decide)
  have later : accept new = true := layout (by decide)
  refine ⟨HeapSafety.retired ?_,HeapSafety.retired ?_,authorized later (i := 1432) (by decide)⟩
  · intro r h
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (bound initial h) (by decide))
  · intro r h
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (bound initial h) (by decide))

theorem retired (tick : Nat) (lo : 1 ≤ tick) (hi : tick < samples) (p width : Nat) :
    redeem (regions (atSample tick)) 1319 61940 p width = none :=
  HeapObserved.inPlace.2.2.2 tick lo hi p width

theorem expanded :
    slot old 61940 0 ∧ ¬ slot old 61940 1 ∧
    slot new 76253 0 ∧ slot new 76253 1 ∧ ¬ slot new 76253 2 :=
  ⟨(before 0).mpr (by decide), fun h => (by decide : ¬ 1 < 1) ((before 1).mp h),
   (after 0).mpr (by decide),(after 1).mpr (by decide),
   fun h => (by decide : ¬ 2 < 2) ((after 2).mp h)⟩

theorem invalidated (i : Nat) : ¬ slot new 61940 i := by
  unfold slot new
  rw [retired 1 (by decide) (by decide)]
  simp

/-- An unrelated register owner retains any byte of a surviving ID
across the first instruction, given successful old- and new-table logs
and the specified install semantics at the boundary. -/
theorem continuous {owner id a n k : Nat} {initial saved incoming result : Memory}
    {pre post : List Store} (first : run (regions old) initial pre = some saved)
    (last : run (regions new) (install old new saved incoming) post = some result)
    (left : ∀ s ∈ pre, s.owner ≠ owner) (right : ∀ s ∈ post, s.owner ≠ owner)
    (known : id ≤ old.high) (hit : redeem (regions new) owner id a n = some a) (hi : k < n) :
    result (a+k) = initial (a+k) := by
  have start : accept old = true := layout (by decide)
  have finish : accept new = true := layout (by decide)
  have next : HeapEpoch.Follows old new := HeapObserved.changes (by decide) (by decide)
  have steps : Steps owner old initial new (install old new saved incoming) :=
    .next .base start finish next first left incoming
  exact (outside (valid finish) last right (live hit) hi).trans (persistent steps known hit hi)

#print axioms packet
#print axioms instruction
#print axioms change
#print axioms capacity
#print axioms before
#print axioms after
#print axioms refresh
#print axioms retired
#print axioms expanded
#print axioms invalidated
#print axioms continuous
end NiuePay.HeapFirst
