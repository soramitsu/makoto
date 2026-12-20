import RetailSchedule
import RetailWire
import OperationalTrace

/-! A conditional result for the actual terminating replay. All premises
other than replay acceptance refer only to the input image and independent
reference files. There are no supplied machine states after the opening,
nor a per-instruction simulation or noninterference hypothesis. -/
namespace NiuePay.RetailEnd
open RetailRunner (State replay published)
open RetailRefinement (view)
open RetailSchedule (Opening Wire stop)
open RetailWalk (trajectory)
open OperationalMachine (Banks CPU)
open OperationalEffects (machine executeMany)
open OperationalGuard (Probe)
open OperationalRetail (configured)
open RetailPublication (program)
open SegmentRetail (Bytes point)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def canonical : Banks where
  reg := fun _ => 0
  control := fun i => RetailBoot.initial.getD i 0
  physical := fun a => RetailBoot.descriptors.getD (a.toNat-0x40000020) 0
  heap := fun _ => 0

theorem profile : configured canonical := by
  refine ⟨fun _ => rfl,?_⟩
  intro i
  have address : (RetailMonitor.address i).toNat = 0x40000020+i.val :=
    Nat.mod_eq_of_lt (by omega)
  simp only [canonical,address,Nat.add_sub_cancel_left,RetailMonitor.boot]

/-- Complete history input. Corresponds fixes all 97 slots and the
4,192 mutable bytes of each of the 33 closing packets. -/
structure Record (img h : ByteArray) (first : State) (fixed : Bytes) : Prop where
  start : Opening img first fixed
  schedule : Wire h
  checkpoints : ∀ i, i < 33 → RetailWire.Corresponds h (stop i) (point fixed (i+1))

variable {img h raw : ByteArray} {first t : State} {fixed : Bytes} {x y : Banks}

theorem evidence (ref : Record img h first fixed) (ok : replay img raw h = .ok t) :
    RetailWalk.Evidence img raw first fixed :=
  RetailSchedule.evidence ref.start ref.schedule
    (fun i hi _s valid layout snap =>
      RetailWire.snapshotSound (ref.checkpoints i hi) valid layout.1 layout.2.1 snap) ok

theorem data (ref : Record img h first fixed) (ok : replay img raw h = .ok t)
    {i : Nat} (hi : i < 20069979) :
    ∃ w e, RetailPacket.Valid raw (trajectory raw first i) (trajectory raw first (i+1)) i w e ∧
      ∀ tr, e.data = some tr → ∀ k, k < tr.bytes →
        RetailCoalescing.Covered raw (trajectory raw first i) e tr k :=
  RetailCoalescing.execution (RetailWalk.packets (evidence ref ok) ok) ref.start.layout hi

theorem arrival (ref : Record img h first fixed) (ok : replay img raw h = .ok t)
    (init : configured x) :
    SegmentReplay.run (machine program) 20069979 ⟨view first.toState,x⟩ =
      some ⟨view t.toState,x⟩ := by
  have r := RetailWalk.arrival (RetailWalk.packets (evidence ref ok) ok)
    init (Nat.le_refl 20069979)
  have last := (RetailWalk.accepted ref.start.opening ok).1.current
  change SegmentReplay.run (machine program) 20069979 ⟨view first.toState,x⟩ =
    some ⟨view (trajectory raw first 20069979).toState,x⟩ at r
  rw [last] at r
  exact r

theorem trace (init : configured x) (other : configured y) (s : State) (n : Nat) :
    (executeMany program n ⟨view s.toState,x⟩).1 =
      (executeMany program n ⟨view s.toState,y⟩).1 ∧
    (SegmentReplay.run (machine program) n ⟨view s.toState,x⟩).map CPU.view =
      (SegmentReplay.run (machine program) n ⟨view s.toState,y⟩).map CPU.view := by
  apply OperationalTrace.retail
  intro p
  cases p with
  | field k => exact (init.1 k).trans (other.1 k).symm
  | entry k => exact (init.2 k).trans (other.2 k).symm

theorem result (ref : Record img h first fixed) (ok : replay img raw h = .ok t)
    (j : Fin 96) :
    published t j = some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  RetailWalk.publishedByte (evidence ref ok) ok profile j

#print axioms profile
#print axioms evidence
#print axioms data
#print axioms arrival
#print axioms trace
#print axioms result
end NiuePay.RetailEnd
