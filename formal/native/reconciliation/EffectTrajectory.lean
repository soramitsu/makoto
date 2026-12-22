import BodyTrajectory
import EffectTables

/-! Match the observed helper trees to the execution request obtained
from each loaded instruction. Event trees are normal projections.
The lemma does not infer a machine effect from the helper contracts. -/
namespace NiuePay.Effects
open Trajectory
open Trajectory.Flat (layout boot reserved Allowed)
open Trajectory.RetailTrajectory (table)
open Body (action request advance effect)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000000

def lookup (req : SailFields.Call) : Option Tree :=
  ((entries req.1).find? (fun entry => entry.1 == req.2)).map Prod.snd

theorem complete : sites.all (fun s => ((request .sail s.2).bind lookup).isSome) = true := by
  decide +kernel

theorem reached {pc w : Nat} (site : (pc,w) ∈ sites) {req : SailFields.Call}
    (s : request .sail w = some req) :
    ∃ t, lookup req = some t ∧ ∀ env choices,
      t.observe true env choices = t.observe false env choices ∧
      t.observe false env choices ≠ [] := by
  have ok := List.all_eq_true.mp complete _ site
  simp only [s,Option.bind_some] at ok
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨t,h,equivalence t⟩

theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ (u : Machine), ∃ e req a t, Allowed j e ∧ SailMemory.Loads e ∧
      action u.1.pc req = some a ∧ lookup req = some t ∧
      (∀ env choices, t.observe true env choices = t.observe false env choices ∧
        t.observe false env choices ≠ []) ∧
      ∀ origin extra,
        advance origin j (boot extra) = some (layout table extra u) ∧
        request origin (RetailTrace.word RetailTraceData.pages u.1.pc) = some req ∧
        effect origin (layout table extra u) = some e ∧
        ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  obtain ⟨u,e,req,a,allowed,reads,taken,all⟩ := Body.everyStep j lt
  have data := (all .sail (fun _ => none)).2.1
  have site : (u.1.pc,RetailTrace.word RetailTraceData.pages u.1.pc) ∈ sites := by
    obtain ⟨x,ran,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
    obtain ⟨u',v,lead,edge⟩ := Flat.cutRun ran j lt
    have located : SailPath.located u'.1.pc = true := by
      apply Classical.byContradiction
      intro bad
      simp [projected,guard,bad,failure] at edge
    have same := (Body.trajectory .sail lead (fun _ => none)).symm.trans
      (all .sail (fun _ => none)).1
    have eq : u'.1.pc = u.1.pc := congrArg Flat.State.pc (Option.some.inj same)
    rw [← eq]
    exact Dispatch.loaded located
  obtain ⟨t,found,same⟩ := reached site data
  exact ⟨u,e,req,a,t,allowed,reads,taken,found,same,all⟩

#print axioms complete
#print axioms reached
#print axioms everyStep
end NiuePay.Effects
