import RetailFetch
import RetailMonitor
import HiddenDispatch

/-! A single retail qualification. The entry, step, write and observation
premises describe only the monitored execution. The transfer theorem uses
the measured instruction mode and the necessary decoder guards. Connecting
semantic actions to actual generated C references is still a premise. -/
namespace NiuePay.RetailExecution
open SegmentReplay (Addr Machine run)
open SegmentRetail (Bytes offset point)
open RetailMonitor (State Table Record baseline boot configuration trajectory writes)
open HiddenState (Decoder Faithful Visits VaryOnly)
open HiddenSupport (selected)
open RetailColumns (atStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

variable {S : Type} {m : Machine S} {d : Decoder S} {s a : S}
variable {states : Nat → S} {ctrl : S → State} {table : S → Table}
variable {store : Nat → Addr → Prop} {fixed : Bytes}

/-- Mode bit nRW is the 28th item of the adapter's observation. -/
def a64 (ctrl : S → State) (u : S) := decide (ctrl u 27 = 0)

structure Evidence (m : Machine S) (s : S) (states : Nat → S)
    (ctrl : S → State) (table : S → Table) (store : Nat → Addr → Prop)
    (fixed : Bytes) : Prop where
  monitor : Record m s states ctrl table store
  domain : ∀ u, ctrl u = baseline → table u = boot → m.allowed u
  input : RetailSeed.Loaded (m.view s).mem
  entry : m.view s = point fixed 0
  seen : ContinuousRetail.Observed m states fixed
  code : RetailTrace.Loaded RetailTraceData.pages (m.view s).mem
  pcs : RetailTrace.Recorded m states RetailTraceData.pieces

theorem mode (ev : Evidence m s states ctrl table store fixed) :
    HiddenDispatch.A64 m (a64 ctrl) s 20069979 := by
  intro i hi u reached
  have bound : i ≤ offset 33 := by rw [ContinuousRetail.offsets.2.2.1]; omega
  have step := ContinuousRetail.through (trajectory ev.monitor ev.domain) bound
  rw [← Option.some.inj (step.symm.trans reached),a64,(configuration ev.monitor bound).1]
  decide

theorem visits (ev : Evidence m s states ctrl table store fixed) :
    Visits m s 20069979 selected :=
  SeededSupport.visits (trajectory ev.monitor ev.domain) (writes ev.monitor)
    (RetailFetch.image (entry := m.view s) ev.code) (RetailFetch.pcs ev.pcs)

/-- Every byte of each observed instruction is identity mapped, read-only
and executable under the checked descriptor interpretation. -/
theorem fetch (ev : Evidence m s states ctrl table store fixed)
    {i : Nat} (hi : i < 20069979) (b : Fin 4) :
    let p := (m.view (states i)).pc.toNat + b.val
    ∃ lo high, RetailMonitor.translate (table (states i)) p lo high = p ∧
      RetailMonitor.writable (RetailMonitor.word (table (states i))
        (RetailMonitor.index p lo high)) = false ∧
      RetailMonitor.executable (RetailMonitor.word (table (states i))
        (RetailMonitor.index p lo high)) = true := by
  have bound : i ≤ offset 33 := by rw [ContinuousRetail.offsets.2.2.1]; omega
  obtain ⟨_,_,site⟩ := visits ev i hi _ (ContinuousRetail.through (trajectory ev.monitor ev.domain) bound)
  have range : 0x100174000 ≤ (m.view (states i)).pc.toNat ∧
      (m.view (states i)).pc.toNat + 4 ≤ 0x1001baa48 :=
    of_decide_eq_true (List.all_eq_true.mp SeededSupport.codeRange _ site)
  rw [(configuration ev.monitor bound).2]
  exact RetailMonitor.image (by omega)

/-- The observed publication does not depend on a hidden-state decoder. -/
theorem actual (ev : Evidence m s states ctrl table store fixed) :
    RetailColumns.Joined m s fixed RetailSeed.million ∧
    ∃ b, run m 20069979 s = some b ∧ m.view b = point fixed 33 ∧
      ∀ p, SegmentRetail.onResult p → (m.view b).mem p =
        some (RetailResult.byteAt (BlockedChain.publish
          (RetailResult.result RetailSeed.million).outcome.totals) (p.toNat-0x330000fa0)) := by
  obtain ⟨ref,_,_,b,ran,_,last,_,_,pub,_⟩ := SeededRetail.actual ev.input ev.entry
    (trajectory ev.monitor ev.domain) (writes ev.monitor) ev.seen
  exact ⟨ref,b,ran,last,pub⟩

theorem alternate (ev : Evidence m s states ctrl table store fixed)
    (faithful : Faithful m d) (direct : HiddenDispatch.DirectOn m d (a64 ctrl) s 20069979)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    SeededSupport.Result m d s a fixed HiddenRegisters.excluded ∧
      Visits m a 20069979 selected := by
  obtain ⟨ind,path⟩ := HiddenDispatch.restrictedOn faithful direct (mode ev) (visits ev) same change
  exact ⟨SeededSupport.transfer ev.input ev.entry (trajectory ev.monitor ev.domain)
    (writes ev.monitor) ev.seen same ind,path⟩

theorem publication (ev : Evidence m s states ctrl table store fixed)
    (faithful : Faithful m d) (direct : HiddenDispatch.DirectOn m d (a64 ctrl) s 20069979)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) (i : Fin 96) :
    (m.view (atStep m a 20069979)).mem (BitVec.ofNat 64 (0x330000fa0+i.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) i.val) :=
  SeededSupport.publication (alternate ev faithful direct same change).1 i

#print axioms mode
#print axioms visits
#print axioms fetch
#print axioms actual
#print axioms alternate
#print axioms publication
end NiuePay.RetailExecution
