import LocalCTransferCall
import HeaderGrow

/-!
Specialization to the mk_fn28 one-entry request for a table bucket. The
choice of length and capacity is shared with the projected C allocation
receipt. The heap copy requires initialization of just the vector's live
length. A request with spare slots or a zero-capacity sentinel, or a
refused allocation, cannot generate this copy.
-/
namespace NativeProof.LocalCGrowRequest
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCMoveArgs (GrowthSlots growthArgs growthLoads)
open LocalCTransferLog (Clock ValidClock)
open LocalCTest (Order word)
open HeaderGrow (next reserve)

def oldSize (cap : Nat) := UInt64.ofNat cap * 48
def newSize (cap : Nat) := UInt64.ofNat (next cap) * 48

variable {len cap s d : Nat}

theorem selected (s d : Nat) (full : len = cap) (live : 0 < cap) (small : cap ≤ 4) :
    reserve len cap s (some d) =
      ⟨true, next cap, some d, [.alloc ((newSize cap).toNat) (some d),
        .copy s d (oldSize cap).toNat, .release s]⟩ ∧
    (oldSize cap).toNat = len*48 ∧ (newSize cap).toNat = next cap*48 ∧
    oldSize cap < newSize cap ∧ newSize cap ≤ 384 := by
  have bounds : cap < WideReserve.slots 48 := Nat.lt_of_le_of_lt small (by decide)
  have half : cap ≤ WideReserve.slots 48 / 2 := Nat.le_trans small (by decide)
  have pos := Nat.ne_of_gt live
  have twice : next cap = cap * 2 := if_neg pos
  have sizes : (oldSize cap).toNat = cap*48 ∧ (newSize cap).toNat = next cap*48 := by
    simp only [oldSize, newSize, twice, UInt64.toNat_mul, UInt64.toNat_ofNat',
      show (48 : UInt64).toNat = 48 by rfl, Nat.mod_eq_of_lt (show cap < 2^64 by omega),
      Nat.mod_eq_of_lt (show cap*2 < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩
  subst len
  rw [HeaderGrow.receipt s (some d) (Nat.le_refl cap) (Nat.le_of_lt bounds),
    if_neg (Nat.lt_irrefl cap), if_neg (Nat.ne_of_lt bounds), sizes.1, sizes.2]
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · simp [GrowC.purchase, GrowC.transfer, HeaderGrow.target, half, pos]
  · rw [UInt64.lt_iff_toNat_lt, sizes.1, sizes.2, twice]
    omega
  · rw [UInt64.le_iff_toNat_le, sizes.2, twice]
    change cap * 2 * 48 ≤ 384
    omega

theorem skipped (s : Nat) (q : Option Nat) (room : len ≤ cap) (small : cap ≤ 8)
    (skip : len < cap ∨ cap = 0 ∨ q = none) :
    ∀ a b n, GrowC.Event.copy a b n ∉ (reserve len cap s q).events := by
  have bounds : cap < WideReserve.slots 48 := Nat.lt_of_le_of_lt small (by decide)
  rw [HeaderGrow.receipt s q room (Nat.le_of_lt bounds), if_neg (Nat.ne_of_lt bounds)]
  intro a b n
  split
  · simp
  · rename_i full
    rcases skip with spare | zero | denied
    · exact False.elim (full spare)
    · cases q <;> simp [GrowC.purchase, GrowC.transfer, zero]
    · simp [GrowC.purchase, denied]

-- Slot addresses come from the C environment. Fields old and fresh
-- must contain the two exact scaled UInt64 operands.
structure Storage (v : Visible) (m prior : Memory) (x : GrowthSlots) (s d len cap : Nat) : Prop where
  dest : word v m x.q 8 = some d
  src : word v m x.p 8 = some s
  old : word v m x.old 8 = some (oldSize cap).toNat
  fresh : word v m x.fresh 8 = some (newSize cap).toNat
  allocated : LocalCMoveSites.Allocation v prior s (cap*48)
  items : LocalCMove.Readable prior s (len*48)
  grant : LocalCCalloc.Grant v prior d (next cap*48)
  priorBytes : ∀ i, i < cap*48 → m (s+i) = prior (s+i)
  newBytes : ∀ i, i < next cap*48 → m (d+i) = LocalCCalloc.granted prior d (next cap*48) (d+i)

theorem transfer {v : Visible} {m t prior : Memory} {f g : Files} {x : GrowthSlots} {c : Clock}
    (p : Policy) (o : Order) (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (full : len = cap) (live : 0 < cap) (small : cap ≤ 4) (a : Storage v m prior x s d len cap) :
    let q := growthArgs d s (oldSize cap) (newSize cap)
    reserve len cap s (some d) =
      ⟨true, next cap, some d, [.alloc (next cap*48) (some d), .copy s d q.width, .release s]⟩ ∧
    q.width = len*48 ∧
    LocalCTransferCall.PreservedAt p v m t f g c .growth (LocalCMoveArgs.growth o x)
      q (growthLoads o x (oldSize cap) (newSize cap)) := by
  obtain ⟨receipt,old,fresh,strict,limit⟩ := selected s d full live small
  have width : (growthArgs d s (oldSize cap) (newSize cap)).width = (oldSize cap).toNat :=
    congrArg UInt64.toNat (if_pos strict)
  refine ⟨by rw [width, ← fresh]; exact receipt, width.trans old, ?_⟩
  exact LocalCTransferCall.growth p o clock mem io a.dest a.src a.old a.fresh
    (by rw [old,full]; omega) (by rw [old,full]; exact a.allocated)
    (by rw [old]; exact a.items) (by rw [fresh]; exact a.grant) limit
    (by rw [old,full]; exact a.priorBytes) (by rw [fresh]; exact a.newBytes)

run_cmd do
  checkNativeProofAxioms ``selected
  checkNativeProofAxioms ``skipped
  checkNativeProofAxioms ``transfer

end NativeProof.LocalCGrowRequest
