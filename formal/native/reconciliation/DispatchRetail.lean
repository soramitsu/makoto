import DispatchHandlers
import BodyTrajectory

/-! Use all four decoder entry points for fetch-level correspondence. The
retail path uses A64 with SEE reset to -1. Commit still uses the previously
qualified normal-path handler projections and the flat memory interface. -/
namespace NiuePay.FullRetail
open Trajectory
open Trajectory.Dispatch (Origin classify sourceCall cCall)
open Trajectory.Flat (State layout boot Allowed reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Registers Memory Effect)
open SailFields (Call)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 500000000

def live (c : Bool) (w : Nat) : Option Call :=
  match NiuePay.Dispatch.decode c "A64" w (-1) with
  | (Int.ofNat tag, .call symbol args) =>
    if handler tag == some symbol then some (tag,args) else none
  | _ => none

def old (w : Nat) := (classify w).bind fun g => sourceCall g w

def links (w : Nat) := (live false w).isSome && decide (live false w = old w)

theorem inventory : HiddenRegisters.sites.all (fun p => links p.2) = true := by decide +kernel

theorem link {pc w : Nat} (site : (pc,w) ∈ HiddenRegisters.sites) (c : Bool) :
    (live c w).isSome = true ∧ live c w = old w := by
  have h := List.all_eq_true.mp inventory _ site
  have eq : live c w = live false w := by
    cases c
    · rfl
    · unfold live
      rw [NiuePay.Dispatch.decode_eq]
  rw [eq]
  simpa only [links,Bool.and_eq_true,decide_eq_true_eq] using h

def request (o : Origin) (w : Nat) : Option Call :=
  match o with
  | .sail => (live false w).bind Body.source
  | .generated => (live true w).bind Body.generated

theorem requests {pc w : Nat} (site : (pc,w) ∈ HiddenRegisters.sites) (o : Origin) :
    request o w = Body.request o w := by
  cases o <;> simp only [request,(link site _).2,old,Body.request,Trajectory.Dispatch.same]
  all_goals cases classify w <;> rfl

def effect (o : Origin) (s : State) : Option Effect := do
  let w ← Flat.fetch s.bytes s.pc
  let req ← request o w
  let op ← Body.action s.pc req
  Body.verifiedIssue o (inflate s.regs) s.bytes s.pc op

def step (o : Origin) (s : State) := (effect o s).map (Flat.commit s)

def advance (o : Origin) : Nat → State → Option State :=
  Nat.rec some (fun _ rest s => (step o s).bind rest)

variable {img : Image} {n i : Nat} {x y : Machine} {o : Origin}

theorem effects (origin : Origin) (ok : projected o img i x = some y) (extra : Memory) :
    effect origin (layout img extra x) = Flat.effect origin (layout img extra x) := by
  have valid : SailPath.located x.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at ok
  rw [← Body.effects origin ok]
  unfold effect Body.effect Body.dispatch
  rw [show (layout img extra x).pc = x.1.pc by rfl,Flat.fetched valid]
  simp only [bind,Option.bind_some,requests (Trajectory.Dispatch.loaded valid)]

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
    ∃ (u : Machine), ∃ e req a, Allowed j e ∧ SailMemory.Loads e ∧ Body.action u.1.pc req = some a ∧
      ∀ origin extra,
      advance origin j (boot extra) = some (layout table extra u) ∧
      request origin (RetailTrace.word RetailTraceData.pages u.1.pc) = some req ∧
      effect origin (layout table extra u) = some e ∧
      ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  obtain ⟨t,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨u,v,lead,edge⟩ := Flat.cutRun ok j lt
  rw [Nat.zero_add] at edge
  obtain ⟨e,safe,reads,record⟩ := SailMemory.retired edge
  have located : SailPath.located u.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at edge
  obtain ⟨req,a,atSite,invoked,_⟩ := Body.agreement (Trajectory.Dispatch.loaded located)
  refine ⟨u,e,req,a,Flat.restrict safe,reads,invoked,fun origin extra =>
    ⟨trajectory origin lead extra,(requests (Trajectory.Dispatch.loaded located) origin).trans (atSite origin),?_,Flat.frame table extra u start⟩⟩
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

#print axioms inventory
#print axioms link
#print axioms requests
#print axioms effects
#print axioms trajectory
#print axioms everyStep
#print axioms retail
end NiuePay.FullRetail
