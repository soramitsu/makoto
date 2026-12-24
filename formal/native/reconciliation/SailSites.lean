import SailControl
import HiddenRegisters

/-! Recheck the ordered branch dispatch on the actual loaded site list.
The closed computation only classifies instructions. No dynamic target,
register, condition outcome or execution state is supplied. -/
namespace NiuePay.SailSites
open SailFields SailControl
open HiddenRegisters (sites)
open RetailDecode (Registers Memory)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def accepts (s : Nat × Nat) : Bool :=
  let choice := dispatch slice SailBranchExcSys.source s.2 0 (fun _ => true)
  if isBranch s.2 then
    let plan := choice.bind (lower target s.1)
    plan.isSome && decide (plan = independent s.1 s.2)
  else choice.isNone

theorem inventory : sites.all accepts = true := by decide +kernel

theorem count : (sites.filter fun s => isBranch s.2).length = 116 := by decide +kernel

theorem plans {pc w : Nat} (site : (pc,w) ∈ sites) (h : isBranch w = true) :
    ∃ plan, fromSource pc w = some plan ∧ fromC pc w = some plan ∧
      independent pc w = some plan := by
  have ok := List.all_eq_true.mp inventory _ site
  simp only [accepts,h,if_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plan,eq⟩ := Option.isSome_iff_exists.mp ok.1
  exact ⟨plan,eq,(operands _ _).trans eq,ok.2.symm.trans eq⟩

/-- Equality includes next PC, explicit link writes and the absence of
memory data events, for every initial register file and memory. -/
theorem branch {pc w : Nat} (site : (pc,w) ∈ sites) (h : isBranch w = true)
    (r : Registers) (m : Memory) :
    RetailDecode.execute r m pc w = (fromSource pc w).bind (effect r pc) ∧
    RetailDecode.execute r m pc w = (fromC pc w).bind (effect r pc) := by
  obtain ⟨_,hs,hc,hi⟩ := plans site h
  rw [execute r m pc w h,hi,hs,hc]
  exact ⟨rfl,rfl⟩

#print axioms inventory
#print axioms count
#print axioms plans
#print axioms branch
end NiuePay.SailSites
