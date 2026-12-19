import RetailCertificate
import ContinuousHidden

/-! Relate the checked deterministic receipt stream to the uninterrupted
execution. Loaded binds the initial bytes to these exact rows. Execution
and hidden dependency evidence remain separate obligations. -/
namespace NiuePay.SeededRetail
open SegmentReplay (Addr Machine run)
open SegmentRetail (Bytes point onResult onStack)
open ContinuousRetail (Observed Trace Writes)
open HiddenState (Decoder Store Faithful Profile history Clean)
open ContinuousHidden (Agreement)
open RetailColumns (Joined atStep)
open RetailPrefixes (Sums Agrees)
open RetailResult (Checked result)
open RetailSeed (million Loaded loaded)
open Batch (Row)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Certified (rs : List Row) : Prop where
  size : rs.length = 1000000
  valid : ∀ r ∈ rs, r.valid
  prefixes : Sums rs
  source : Checked rs (result rs)

private theorem combine {rs : List Row} (size : rs.length = 1000000)
    (good : ∀ r ∈ rs, r.valid) (sums : Sums rs) : Certified rs := by
  have full := sums 16 (by decide)
  rw [List.take_of_length_le (by omega)] at full
  exact ⟨size,good,sums,RetailResult.source size good (full.trans RetailPrefixes.endpoints.2.2)⟩

theorem certified : Certified million :=
  combine (RetailSeed.length _ _) (RetailSeed.valid _ _) RetailCertificate.sums

variable {S : Type} {m : Machine S} {d : Decoder S} {pin : Store} {s a t : S}
variable {store : Nat → Addr → Prop} {fixed : Bytes}

/-- No locality or hidden support premise is needed for this entry. -/
theorem actual (img : Loaded (m.view s).mem)
    (entry : m.view s = point fixed 0) {states : Nat → S} (trace : Trace m s states)
    (log : Writes m states store) (seen : Observed m states fixed) :
    Joined m s fixed million ∧
    (∀ k, k < 16 → ∃ xs ys rest,
      BlockedChain.partition million = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m s xs ys) ∧
    (m.view s).pc = 0x100177628 ∧
    ∃ b, run m 20069979 s = some b ∧ m.allowed b ∧
      m.view b = point fixed 33 ∧ (m.view b).pc = 0x340000000 ∧
      (m.view b).sp = 0x30ffff5b0 ∧
      (∀ addr, onResult addr → (m.view b).mem addr = some (RetailResult.byteAt
        (BlockedChain.publish (result million).outcome.totals) (addr.toNat-0x330000fa0))) ∧
      ∀ addr, ¬onStack addr → ¬onResult addr →
        (m.view b).mem addr = (m.view s).mem addr :=
  ContinuousRetail.retail (loaded.mp img) certified.valid certified.prefixes entry trace log seen

/-- A faithful decoder and clean reference history suffice to transfer
this result to an admissible entry with the same visible state. -/
theorem alternate (faithful : Faithful m d) (profile : Profile m d pin)
    (ready : m.allowed s) (clean : Clean (history m d 20069979 s))
    (ok : run m 20069979 s = some t)
    (img : Loaded (m.view s).mem) (entry : m.view s = point fixed 0)
    (log : Writes m (atStep m s) store) (seen : Observed m (atStep m s) fixed)
    (other : m.allowed a) (same : m.view s = m.view a) :
    Agreement m d s a ∧ Joined m a fixed million ∧
    (∀ k, k < 16 → ∃ xs ys rest,
      BlockedChain.partition million = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m a xs ys) ∧
    (m.view a).pc = 0x100177628 ∧
    ∃ b, run m 20069979 a = some b ∧ m.allowed b ∧ m.view b = m.view t ∧
      m.view b = point fixed 33 ∧ (m.view b).pc = 0x340000000 ∧
      (m.view b).sp = 0x30ffff5b0 ∧
      (∀ addr, onResult addr → (m.view b).mem addr = some (RetailResult.byteAt
        (BlockedChain.publish (result million).outcome.totals) (addr.toNat-0x330000fa0))) ∧
      ∀ addr, ¬onStack addr → ¬onResult addr →
        (m.view b).mem addr = (m.view a).mem addr :=
  ContinuousHidden.retail faithful profile ready clean ok (loaded.mp img) certified.valid certified.prefixes
    entry log seen other same

#print axioms certified
#print axioms actual
#print axioms alternate
end NiuePay.SeededRetail
