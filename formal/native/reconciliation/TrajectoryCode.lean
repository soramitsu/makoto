import TrajectoryRun
import TrajectoryEdges
import TrajectoryEnter
import TrajectoryBody
import TrajectoryLeave
import TrajectoryMaintenance
import TrajectoryPayment
import TrajectoryFinish
import SailPath

/-! Every instruction pair used by a specialization is in the loaded
retail image. The execution theorems expose no list of instructions,
predicted control flow, intermediate register values or data accesses. -/
namespace NiuePay.Trajectory
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 65536

def callee (pc : Nat) := decide (0x1001b89d0 ≤ pc)

def imageCode : Code := fun pc =>
  if callee pc && SailPath.located pc then some (RetailTrace.word RetailTraceData.pages pc) else none

theorem setupVerified : Verified imageCode 67 (eval setupCode) :=
  block setupCode (by decide +kernel) (eval setupCode) (fun _ _ => rfl)

theorem enterVerified : Verified imageCode 31 enter :=
  block enterCode (by decide +kernel) enter enter_eq

theorem bodyVerified : Verified imageCode 156 body :=
  block bodyCode (by decide +kernel) body body_eq

theorem leaveVerified : Verified imageCode 98 leave :=
  block leaveCode (by decide +kernel) leave leave_eq

theorem prepareVerified : Verified imageCode 140 (eval prepareCode) :=
  block prepareCode (by decide +kernel) (eval prepareCode) (fun _ _ => rfl)

theorem maintenanceVerified : Verified imageCode 29 maintenance :=
  block maintenanceCode (by decide +kernel) maintenance maintenance_eq

theorem paymentVerified : Verified imageCode 37 payment :=
  block paymentCode (by decide +kernel) payment payment_eq

theorem finishVerified : Verified imageCode 67 finish :=
  block finishCode (by decide +kernel) finish finish_eq

theorem batchVerified : Verified imageCode 5121
    (fun r s => leave r (rounds (body r) 32 (enter r s))) :=
  chain enterVerified (chain (repeated bodyVerified 32) leaveVerified)

def cost : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, bits => (if bits.testBit 0 then 37 else 29) + cost n (bits >>> 1)

theorem picksVerified (n bits : Nat) :
    Verified imageCode (cost n bits) (fun r => picks r n bits) := by
  induction n generalizing bits with
  | zero =>
    intro img r h s ok
    exact ⟨ok,ok,rfl⟩
  | succ n ih =>
    rw [cost]
    have same (r : Reader) : picks r (n+1) bits =
        fun s => picks r n (bits >>> 1) ((if bits.testBit 0 then payment else maintenance) r s) :=
      funext fun _ => by rw [picks]
    simp only [same]
    cases bits.testBit 0 with
    | false => exact fun {_ _} h s ok => chain maintenanceVerified (ih (bits >>> 1)) h s ok
    | true => exact fun {_ _} h s ok => chain paymentVerified (ih (bits >>> 1)) h s ok

theorem suffixVerified (n bits : Nat) :
    Verified imageCode (140 + (cost n bits + 67))
      (fun r s => finish r (picks r n bits (eval prepareCode r s))) :=
  chain prepareVerified (chain (picksVerified n bits) finishVerified)

theorem runComputed {f : Block} {n : Nat} {img : Image} {w : Window} {s t : Frame}
    (b : Verified imageCode n f) (c : Covers img w)
    (v : Computed (f (reader w)) s t) : Runs imageCode img n s t := by
  have ok : (f (reader w) s).ok = true := v.equal.symm ▸ v.good
  have run := b (valid c) s ok
  rw [v.equal] at run
  exact run

#print axioms setupVerified
#print axioms batchVerified
#print axioms suffixVerified
#print axioms runComputed
end NiuePay.Trajectory
