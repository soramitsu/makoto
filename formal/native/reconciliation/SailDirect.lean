import TrajectoryLoaded
import SailAddSites
import SailMemoryAccess
import SailScalarSites
import SailVectorSites

/-! The projected instruction machine uses the tag and arguments from
the selected ordered decoder. No path table, reconstruction of an
instruction word, or fallback to the word interpreter in its step. -/
namespace NiuePay.SailDirect
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (State layout boot Allowed reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Memory Effect)
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

open HiddenRegisters (sites)
open RetailDecode (Registers)

def groups (w : Nat) : List Bool :=
  [SailControl.isBranch w,SailAddition.chosen w,SailMemory.chosen w,
    SailScalar.chosen w,SailVector.chosen w]

/-- Each loaded site selects exactly one component. -/
theorem partition : sites.length = 971 ∧
    sites.all (fun s => (groups s.2).count true == 1) = true := by decide +kernel

def dispatch (o : Origin) (r : Registers) (m : Memory) (pc w : Nat) : Option Effect :=
  if SailControl.isBranch w then
    let plan := match o with
      | .sail => SailControl.fromSource pc w
      | .generated => SailControl.fromC pc w
    plan.bind (SailControl.effect r pc)
  else if SailAddition.chosen w then SailAddition.handler o r pc w
  else if SailMemory.chosen w then SailMemory.handler o r m pc w
  else if SailScalar.chosen w then SailScalar.handler o r pc w
  else if SailVector.chosen w then SailVector.handler o r pc w
  else none

theorem faithful {pc w : Nat} (site : (pc,w) ∈ sites) (o : Origin) (r : Registers) (m : Memory) :
    dispatch o r m pc w = RetailDecode.execute r m pc w := by
  unfold dispatch
  split
  · rename_i branch
    cases o
    · exact (SailSites.branch site branch r m).1.symm
    · exact (SailSites.branch site branch r m).2.symm
  split
  · exact SailAddition.agrees site (by assumption) o r m
  split
  · exact SailMemory.agrees site (by assumption) o r m
  split
  · exact SailScalar.agrees site (by assumption) o r m
  split
  · exact SailVector.agrees site (by assumption) o r m
  rename_i br add mem scalar vector
  have overlap := List.all_eq_true.mp partition.2 _ site
  simp [groups,br,add,mem,scalar,vector] at overlap

def effect (origin : Origin) (s : State) : Option Effect := do
  let w ← Flat.fetch s.bytes s.pc
  dispatch origin (inflate s.regs) s.bytes s.pc w

def step (origin : Origin) (s : State) := (effect origin s).map (Flat.commit s)

def advance (origin : Origin) : Nat → State → Option State :=
  Nat.rec some (fun _ rest s => (step origin s).bind rest)

variable {img : Image} {n i : Nat} {x y : Machine} {o : Origin}

theorem effects (origin : Origin) (ok : projected o img i x = some y) (extra : Memory) :
    effect origin (layout img extra x) = Flat.effect origin (layout img extra x) := by
  have valid : SailPath.located x.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at ok
  have site := Dispatch.loaded valid
  unfold effect Flat.effect
  rw [show (layout img extra x).pc = x.1.pc by rfl,Flat.fetched valid]
  simp only [bind,Option.bind_some]
  rw [faithful site,Dispatch.faithful origin _ _ site]

theorem trajectory (origin : Origin) (ok : run (projected o img) n i x = some y) (extra : Memory) :
    advance origin n (layout img extra x) = some (layout img extra y) := by
  induction n generalizing x i with
  | zero =>
    change some x = some y at ok
    cases ok
    rfl
  | succ n ih =>
    change (projected o img i x).bind (run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    change (step origin (layout img extra x)).bind (advance origin n) = _
    rw [step,effects origin first,← Flat.observes,Flat.simulation origin first]
    exact ih rest

theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ u e, Allowed j e ∧ SailMemory.Loads e ∧ ∀ origin extra,
      advance origin j (boot extra) = some (layout table extra u) ∧
      effect origin (layout table extra u) = some e ∧
      ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  obtain ⟨t,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨u,v,lead,edge⟩ := Flat.cutRun ok j lt
  rw [Nat.zero_add] at edge
  obtain ⟨e,safe,reads,record⟩ := SailMemory.retired edge
  refine ⟨u,e,Flat.restrict safe,reads,fun origin extra =>
    ⟨trajectory origin lead extra,?_,Flat.frame table extra u start⟩⟩
  rw [effects origin edge,record]

theorem retail :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, t.1.pc = 0x340000000 ∧ ∀ origin extra,
      advance origin 20069979 (boot extra) = some (layout table extra t) ∧
      (∀ a, ¬ reserved a → (layout table extra t).bytes a = (boot extra).bytes a) ∧
      ∀ i : Fin 96, (layout table extra t).bytes (SailEntry.destination+i.val) =
        some (RetailResult.byteAt
          (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) i.val).toNat := by
  obtain ⟨checked,t,pc,all⟩ := Flat.retail
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  refine ⟨checked,t,pc,?_⟩
  intro origin extra
  obtain ⟨ran,frame,out⟩ := all origin extra
  have same : layout table extra u = layout table extra t :=
    Option.some.inj ((Flat.trajectory origin ok extra).symm.trans ran)
  exact ⟨(trajectory origin ok extra).trans (congrArg some same),frame,out⟩

#print axioms partition
#print axioms faithful
#print axioms effects
#print axioms trajectory
#print axioms everyStep
#print axioms retail
end NiuePay.SailDirect
