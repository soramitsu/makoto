import CarryBodySites
import BodyFunctions
import BodyPlan

/-! Join the independent decode-body paths to the ordered decoder tables.
Test all inputs at each loaded address before interpreting any effects.
No failing request can discharge the check, even if both readers fail. -/
namespace NiuePay.Body
open SailFields (Call)
open Trajectory.Dispatch (Origin classify sourceCall cCall)
open HiddenRegisters (sites)
open RetailDecode (Registers Memory Effect)
set_option maxRecDepth 65536
set_option maxHeartbeats 500000000
set_option autoImplicit false

def request (o : Origin) (w : Nat) : Option Call := do
  let g ← classify w
  match o with
  | .sail => (sourceCall g w).bind source
  | .generated => (cCall g w).bind generated

def accepts (pc w : Nat) : Bool :=
  match request .sail w with
  | none => false
  | some req =>
    let a := action pc req
    a.isSome && decide (request .generated w = some req) && decide (a = expected pc w)

theorem inventory : sites.all (fun s => accepts s.1 s.2) = true := by decide +kernel

theorem agreement {pc w : Nat} (site : (pc,w) ∈ sites) :
    ∃ req a, (∀ o, request o w = some req) ∧ action pc req = some a ∧ expected pc w = some a := by
  have ok := List.all_eq_true.mp inventory _ site
  simp only [accepts] at ok
  split at ok
  · contradiction
  rename_i req src
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨someAction,gen⟩,eq⟩ := ok
  obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp someAction
  refine ⟨req,a,?_,hit,eq.symm.trans hit⟩
  intro o
  cases o
  · exact src
  · exact gen

def verifiedIssue (o : Origin) (r : Registers) (m : Memory) (pc : Nat) : Action → Option Effect
  | .add p => (CarryBody.writes o r p).map fun w => ⟨RetailDecode.cut (pc+4) 64,w,none⟩
  | a => issue r m pc a

theorem verifiedEq (o : Origin) (r : Registers) (m : Memory) (pc : Nat) :
    verifiedIssue o r m pc = issue r m pc := by
  funext a
  cases a <;> simp [verifiedIssue,CarryBody.sites,issue]

def dispatch (o : Origin) (r : Registers) (m : Memory) (pc w : Nat) : Option Effect := do
  let req ← request o w
  let op ← action pc req
  verifiedIssue o r m pc op

theorem faithful {pc w : Nat} (site : (pc,w) ∈ sites) (o : Origin) (r : Registers) (m : Memory) :
    dispatch o r m pc w = RetailDecode.execute r m pc w := by
  obtain ⟨req,a,h,reqEq,expectedEq⟩ := agreement site
  rw [← SailDirect.faithful site .sail,← prior,expectedEq]
  simp only [dispatch,verifiedEq,h o,reqEq,bind,Option.bind_some]

#print axioms inventory
#print axioms agreement
#print axioms verifiedEq
#print axioms faithful
end NiuePay.Body
