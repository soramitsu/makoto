import BlockedChain
import SegmentRetail
import Headroom

/-! Relate the grouped checked program to the exact 96 returned bytes of
the retail run. The row predicates and seven ordinary natural-number sums
are checked externally against the same seeded input as the machine
fixture. They do not assume a successful run, an output or a bound on a
partial ledger. The machine side still requires SegmentRetail.Evidence. -/
namespace NiuePay.RetailResult
open Batch
open BlockedChain (Report drive partition publish million)
open BlockedSource (checkedStep unpack)
open SegmentRetail (Bytes point Evidence onResult onStack output octet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def opening : Totals := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
def result (rs : List Row) : Report := drive opening (partition rs)

/-- The row tests in vector_schedule.prefixes. -/
def scheduledRow (r : Row) : Prop :=
  r.s.toNat = r.c.toNat + r.w.toNat ∧ r.s.toNat ≤ 1000 ∧
    ((r.k = 0 ∧ r.n = 0 ∧ r.f = 4) ∨
     (r.k = 1 ∧ r.f = 11 ∧ 1 ≤ r.n.toNat ∧ r.n.toNat ≤ 3 ∧
      r.w = 0 ∧ r.ac = r.n ∧ r.af = r.c))

theorem valid {r : Row} (h : scheduledRow r) : r.valid := by
  obtain ⟨sum, _, kind⟩ := h
  refine ⟨sum.symm, ?_⟩
  rcases kind with ⟨k,n,f⟩ | ⟨k,f,n,_,w,ac,af⟩
  · exact .inl ⟨k, by rw [f]; decide, n⟩
  · exact .inr ⟨k, by rw [f]; decide, w, by intro z; simp [z] at n, ac, af⟩

/-- The input aggregate, in schedule order, before packing or permutation. -/
def aggregate (rs : List Row) : BlockedTotals.Totals :=
  ⟨(rs.map (fun r => if r.k = 0 then 1 else 0)).sum,
   (rs.map (fun r => if r.k = 0 then r.s.toNat else 0)).sum,
   (rs.map (fun r => if r.k = 0 then r.c.toNat else 0)).sum,
   (rs.map (fun r => if r.k = 0 then r.w.toNat else 0)).sum,
   (rs.map (fun r => if r.k = 1 then 1 else 0)).sum,
   (rs.map (fun r => if r.k = 1 then r.n.toNat else 0)).sum,
   (rs.map (fun r => if r.k = 1 then r.c.toNat else 0)).sum⟩

def expected : BlockedTotals.Totals :=
  ⟨199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050⟩

variable {rs : List Row}

/-- Every accepted prefix leaves a full unit of headroom for each
remaining row, even if all the low limbs carry on every such row. -/
theorem headroom {t : Totals} (ok : Accepted checkedStep opening rs t)
    (size : rs.length ≤ 1000000) : Headroom t (1000000 - rs.length) := by
  rw [BlockedSource.checkedStepEq] at ok
  induction ok with
  | nil =>
    unfold Headroom
    decide
  | @snoc t u done row prior commit ih =>
    rw [List.length_append, List.length_singleton] at size ⊢
    have room := ih (by omega)
    rw [show 1000000 - done.length = 1000000 - (done.length + 1) + 1 by omega] at room
    exact roomRemaining room commit

theorem noRefusal (size : rs.length = 1000000) (good : ∀ r ∈ rs, r.valid) :
    (result rs).outcome.code = 0 := by
  have ok : BlockedChain.Million opening rs (result rs) := million opening size
  apply Classical.byContradiction
  intro bad
  obtain ⟨lt, _, _, _, _, r, atRow, failed⟩ := ok.failure bad
  obtain ⟨done, _, _, used, accepted, _⟩ := ok.exactCore
  have room := headroom accepted (by omega)
  obtain ⟨sum, flags⟩ := good r (List.mem_of_getElem? atRow)
  generalize (result rs).outcome.code = code at failed
  cases failed with
  | mismatch h => exact h sum
  | maintenance k h =>
    rcases flags with ⟨_, f⟩ | ⟨other, _⟩
    · exact h f
    · simp [other] at k
  | payment k h =>
    rcases flags with ⟨other, _⟩ | ⟨_, f⟩
    · simp [other] at k
    · exact h f
  | kind h => rcases flags with ⟨k, _⟩ | ⟨k, _⟩ <;> simp [k] at h
  | counter full | amount full =>
    simp only [BitVec.toNat_eq] at full
    unfold Headroom at room
    omega

private theorem fromSums {t : Totals}
    (h : Sums opening t (fun weight => (rs.map weight).sum)) :
    unpack t = aggregate rs := by
  unfold unpack aggregate
  rw [h.maintenanceReceipts, h.scheduled, h.collected, h.waived,
      h.paymentReceipts, h.qualifying, h.paymentCollected]
  simp [opening, wide]

/-- The caller's physical word order is different from the seven input sums. -/
def words : List Word :=
  [83800600, 0, 79651843, 0, 4148757, 0, 1599865, 0, 199782, 800218, 10690050, 0]

def encode (ws : List Word) : Nat :=
  ws.foldr (fun w more => w.toNat + (more <<< 64)) 0

structure Checked (rs : List Row) (r : Report) : Prop where
  exactCore : Exact checkedStep opening rs r.outcome
  accepted : r.outcome.accepted.toNat = 1000000
  success : r.outcome.code = 0
  totals : unpack r.outcome.totals = expected
  calls : r.calls = 16
  assertion : r.assertion = none
  published : r.published = some (publish r.outcome.totals)
  physical : publish r.outcome.totals = words
  encoded : encode (publish r.outcome.totals) = output

theorem source (size : rs.length = 1000000) (good : ∀ r ∈ rs, r.valid)
    (sums : aggregate rs = expected) : Checked rs (result rs) := by
  have ok : BlockedChain.Million opening rs (result rs) := million opening size
  have done := noRefusal size good
  obtain ⟨calls, assertion, published⟩ := ok.success done
  have used := ok.complete.mp done
  have total := ok.sums
  rw [used, ← size, List.take_length] at total
  have exactTotals := (fromSums total).trans sums
  have physical : publish (result rs).outcome.totals = words := by
    rw [← BlockedSource.restore (result rs).outcome, BlockedSource.observe, exactTotals]
    simp only [publish, BlockedSource.pack]
    decide
  refine ⟨ok.exactCore,used,done,exactTotals,calls,assertion,published,physical,?_⟩
  rw [physical]
  rfl

/-- Extract the requested byte from the corresponding published word.
The finite check proves the order for all offsets, including high limbs. -/
def byteAt (ws : List Word) (i : Nat) : BitVec 8 :=
  octet (ws.getD (i / 8) 0).toNat (i % 8)

theorem encoding : words.length = 12 ∧ encode words = output ∧
    ∀ i : Fin 96, octet output i.val = byteAt words i.val := by decide

/-- The machine evidence is for the single measured trace. The result
compares it with every valid input having the measured aggregate. The
caller must associate the row list with the observed input columns. -/
theorem retail {S : Type} {m : SegmentReplay.Machine S} {fixed : Bytes} {s : S}
    (size : rs.length = 1000000) (good : ∀ r ∈ rs, r.valid)
    (sums : aggregate rs = expected)
    (allowed : m.allowed s) (entry : m.view s = point fixed 0)
    (evidence : Evidence m fixed) :
    Checked rs (result rs) ∧ (m.view s).pc = 0x100177628 ∧
    ∃ t, SegmentReplay.run m 20069979 s = some t ∧ m.allowed t ∧
      m.view t = point fixed 33 ∧ (m.view t).pc = 0x340000000 ∧
      (m.view t).sp = 0x30ffff5b0 ∧
      (∀ a, onResult a → (m.view t).mem a =
        some (byteAt (publish (result rs).outcome.totals) (a.toNat-0x330000fa0))) ∧
      ∀ a, ¬onStack a → ¬onResult a → (m.view t).mem a = (m.view s).mem a := by
  have ok := source size good sums
  obtain ⟨pc,t,ran,admitT,view,ret,sp,observed,stable⟩ :=
    SegmentRetail.retail allowed entry evidence
  refine ⟨ok,pc,t,ran,admitT,view,ret,sp,?_,stable⟩
  intro a hit
  have range : a.toNat-0x330000fa0 < 96 := by unfold onResult at hit; omega
  rw [observed a hit, ok.physical, encoding.2.2 ⟨_,range⟩]

#print axioms valid
#print axioms headroom
#print axioms noRefusal
#print axioms source
#print axioms encoding
#print axioms retail
end NiuePay.RetailResult
