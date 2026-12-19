import RetailTraceData

/-! Discharge the two restricted-dispatch premises from one loaded image
and one ordered PC observation. The original observation, translation to
the machine view, decoder fidelity and graph effects are still external. -/
namespace NiuePay.RetailFetch
open SegmentReplay (Addr Machine View)
open SegmentRetail (Bytes offset duration point)
open SegmentRetailData (costs)
open ContinuousRetail (Observed Trace Writes)
open HiddenState (Decoder Faithful Visits VaryOnly)
open HiddenRegisters (sites)
open HiddenSupport (selected)
open RetailTrace (stream addresses emit cost safe Recorded Loaded matchesSite)
open RetailTraceData (ranges pieces pages)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem inventory : addresses ranges = sites.map Prod.fst := by decide +kernel
theorem bounds : pieces.all (safe ranges) = true := by decide +kernel
theorem timing : pieces.map cost = costs := by decide +kernel
theorem words : sites.all (matchesSite pages) = true := by decide +kernel

theorem count : (stream pieces).length = 20069979 ∧ pieces.length = 33 := by
  rw [RetailTrace.total,timing]
  decide

/-- Each PC in the trace file is a four-byte little-endian displacement
from the relocated base. Reconstructing an absolute PC cannot wrap or
discard high bits anywhere in this list. -/
abbrev FourBytes := BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8

def encode (pc : Nat) : FourBytes :=
  let n := pc-0x100174000
  (BitVec.ofNat 8 n,BitVec.ofNat 8 (n/256),BitVec.ofNat 8 (n/65536),
   BitVec.ofNat 8 (n/16777216))

def decode (b : FourBytes) : Nat :=
  0x100174000 + b.1.toNat + 256*b.2.1.toNat + 65536*b.2.2.1.toNat + 16777216*b.2.2.2.toNat

theorem lossless {pc : Nat} (hit : pc ∈ stream pieces) : decode (encode pc) = pc := by
  obtain ⟨⟨p,w⟩,site,loc⟩ := List.mem_map.mp (RetailTrace.listed inventory bounds hit)
  change p = pc at loc
  subst p
  have range : 0x100174000 ≤ pc ∧ pc+4 ≤ 0x1001baa48 :=
    of_decide_eq_true (List.all_eq_true.mp SeededSupport.codeRange _ site)
  simp only [decode,encode,BitVec.toNat_ofNat]
  omega

/-- Reject an overlong or unaligned span, a surplus branch bit, a
changed instruction, and a missing page even if the proposed word is zero. -/
theorem controls :
    safe ranges (.span 0x100177628 10) = true ∧
    safe ranges (.span 0x100177628 11) = false ∧
    safe ranges (.span 0x10017762a 1) = false ∧
    safe ranges (.choices 1 2 (.span 0x100177628 1) (.span 0x100177628 1)) = false ∧
    matchesSite pages (0x100177080,0xd102c3fe) = false ∧
    matchesSite (fun _ => none) (0x100177080,0) = false := by decide +kernel

variable {S : Type} {m : Machine S} {s a : S} {states : Nat → S}
variable {store : Nat → Addr → Prop} {fixed : Bytes} {d : Decoder S}

/-- Reading any one of the 33 observed intervals produces the indicated
piece, including its last pre-step address. -/
theorem cut (recorded : Recorded m states pieces) (i : Fin 33) :
    (((List.range 20069979).map (fun j => (m.view (states j)).pc.toNat)).drop
      (offset i.val)).take (duration i.val) =
    emit (pieces[i.val]'(by rw [count.2]; exact i.isLt)) := by
  rw [recorded]
  exact RetailTrace.segment timing (by rw [count.2]; exact i.isLt)

theorem pcs (recorded : Recorded m states pieces) : SeededSupport.PCs m states :=
  RetailTrace.pcs inventory bounds recorded

theorem image {entry : View} (loaded : Loaded pages entry.mem) : SeededSupport.Image entry :=
  RetailTrace.image words loaded

theorem visits (trace : Trace m s states) (log : Writes m states store)
    (loaded : Loaded pages (m.view s).mem) (recorded : Recorded m states pieces) :
    Visits m s 20069979 selected :=
  SeededSupport.visits trace log (image loaded) (pcs recorded)

/-- The alternate execution supplies neither a PC trace nor fetch data.
No hidden register outside the excluded list may change at entry. -/
theorem restricted (faithful : Faithful m d) (effects : HiddenClosure.Effects d false selected)
    (img : RetailSeed.Loaded (m.view s).mem) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed)
    (loaded : Loaded pages (m.view s).mem) (recorded : Recorded m states pieces)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    SeededSupport.Result m d s a fixed HiddenRegisters.excluded ∧
      Visits m s 20069979 selected ∧ Visits m a 20069979 selected :=
  SeededSupport.restricted faithful effects img entry trace log seen
    (image loaded) (pcs recorded) same change

#print axioms inventory
#print axioms bounds
#print axioms timing
#print axioms words
#print axioms count
#print axioms lossless
#print axioms controls
#print axioms cut
#print axioms pcs
#print axioms image
#print axioms visits
#print axioms restricted
end NiuePay.RetailFetch
