import CaptureValidity

/-!
The seeded retail workload in the measured Rust self-check. The
state is the unmultiplied xorshift word. Only the returned draw uses
the wrapping product. Maintenance on the waiver branch consumes a
fourth draw. All other paths consume three.
-/
namespace NiuePay.A64.Deferred.Capture.Retail
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def seed : Word := 0x0123456789abcdef
def month : Word := 1793530800000

def next (state : Word) : Word × Word :=
  let x := state ^^^ (state >>> 12)
  let y := x ^^^ (x <<< 25)
  let z := y ^^^ (y >>> 27)
  (z * 0x2545f4914f6cdd1d, z)

private def tariff (draw : Word) : Word :=
  match (draw % 5).toNat with
  | 0 => 100
  | 1 => 200
  | 2 => 300
  | 3 => 500
  | _ => 1000

private def maintenance (s c : Word) : Receipt :=
  ⟨7, .maintenance, month, 1, s, c, s-c, 0, none, some (month+1), none⟩

private def payment (c n : Word) : Receipt :=
  ⟨7, .payment, month, 1, c, c, 0, n,
    some 0x0909090909090909090909090909090909090909090909090909090909090909,
    none, some ⟨7, month, 1, n, c⟩⟩

private def choose (kind value fee state : Word) : Receipt × Word :=
  if kind % 5 = 0 then
    let s := tariff value
    if fee % 10 = 0 then
      let draw := next state
      (maintenance s (draw.1 % s), draw.2)
    else (maintenance s s, state)
  else
    let n := 1 + value % 3
    let c := if fee % 3 = 0 then 0 else n * 10
    (payment c n, state)

def receipt (state : Word) : Receipt × Word :=
  let a := next state
  let b := next a.2
  let c := next b.2
  choose a.1 b.1 c.1 c.2

def generate : Nat → Word → List Receipt
  | 0, _ => []
  | n+1, state =>
    let row := receipt state
    row.1 :: generate n row.2

private theorem maintenanceOk (s c : Word) (h : c ≤ s) : valid (maintenance s c) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change c.toNat + (s-c).toNat = s.toNat
  rw [BitVec.toNat_sub_of_le h]
  exact Nat.add_sub_of_le (BitVec.le_def.mp h)

private theorem paymentOk (c draw : Word) : valid (payment c (1 + draw % 3)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change 1 + draw % 3 ≠ (0 : Word)
  rw [Ne, BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_umod]
  change (1 + draw.toNat % 3) % 2^64 ≠ 0
  omega

private theorem properties (kind value fee state : Word) :
    let r := (choose kind value fee state).1
    valid r ∧ r.account = 7 ∧ r.revision = 1 := by
  dsimp only [choose]
  split
  · split
    · have pos : 0 < tariff value := by unfold tariff; split <;> decide
      have bound := BitVec.lt_def.mp (BitVec.umod_lt (next state).1 pos)
      exact ⟨maintenanceOk _ _ (BitVec.le_def.mpr (Nat.le_of_lt bound)), rfl, rfl⟩
    · exact ⟨maintenanceOk _ _ (BitVec.le_def.mpr (Nat.le_refl _)), rfl, rfl⟩
  · exact ⟨paymentOk _ _, rfl, rfl⟩

private theorem generated (state : Word) :
    let r := (receipt state).1
    valid r ∧ r.account = 7 ∧ r.revision = 1 :=
  let a := next state
  let b := next a.2
  let c := next b.2
  properties a.1 b.1 c.1 c.2

theorem validReceipt (state : Word) : valid (receipt state).1 :=
  (generated state).1

theorem count (n : Nat) (state : Word) : (generate n state).length = n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih => rw [generate, List.length_cons, ih]

private theorem every (n : Nat) (state : Word) :
    ∀ r ∈ generate n state, valid r ∧ r.account = 7 ∧ r.revision = 1 := by
  induction n generalizing state with
  | zero => simp [generate]
  | succ n ih =>
    intro r hr
    rw [generate, List.mem_cons] at hr
    rcases hr with rfl | later
    · exact generated state
    · exact ih _ _ later

theorem allValid (n : Nat) (state : Word) : ∀ r ∈ generate n state, valid r :=
  fun r h => (every n state r h).1

theorem allFixed (n : Nat) (state : Word) :
    ∀ r ∈ generate n state, r.account = 7 ∧ r.revision = 1 :=
  fun r h => (every n state r h).2

private def observe (r : Receipt) : Nat × Nat × Nat :=
  match r.kind with
  | .maintenance => (0, r.scheduled.toNat, r.collected.toNat)
  | .payment => (1, r.count.toNat, r.collected.toNat)

/-- Independent draw trace from capture_probe.py. Row 48 consumes
the extra draw to collect 66 of 100. Row 49 checks the next state. -/
theorem «prefix» : (generate 50 seed).map observe =
    [(1,1,10), (1,2,20), (1,3,30), (1,3,0), (1,2,20),
     (1,1,0), (0,300,300), (1,3,30), (1,3,30), (1,3,0),
     (1,1,0), (1,1,10), (1,1,0), (1,1,10), (1,3,30),
     (0,500,500), (0,100,100), (1,2,20), (1,3,30), (1,2,20),
     (1,2,20), (1,2,20), (1,1,0), (1,2,20), (1,1,0),
     (1,3,0), (1,3,30), (1,3,30), (1,1,0), (1,3,30),
     (1,3,0), (1,1,10), (1,2,20), (1,2,20), (0,1000,1000),
     (1,1,10), (1,1,10), (1,1,10), (1,2,0), (1,3,30),
     (0,100,100), (1,1,10), (0,300,300), (1,1,10), (1,2,20),
     (1,3,30), (1,1,10), (1,2,20), (0,100,66), (1,1,10)] := by decide +kernel

#print axioms validReceipt
#print axioms count
#print axioms allValid
#print axioms allFixed
#print axioms «prefix»
end NiuePay.A64.Deferred.Capture.Retail
