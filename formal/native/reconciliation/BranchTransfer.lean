import BranchArbitrary

/-! Transfer of the RET result to a freshly read pair of helper models.
Does not rely on the hand-edited C candidate or the comparison with the
older revision. The caller checks both projections and the table binding. -/
namespace NiuePay.BranchTransfer
open Trajectory
open Trajectory.Flat (layout boot reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Memory)
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def Matches (a b : Model) : Prop :=
  Valid a ∧ a.hint = true ∧ a.reset = true ∧ a = b

variable {a b : Model}

/-- Include the complete branch state, starting at reset, without a
hypothesis that the input matches any particular retail layout. -/
theorem arbitrary (ok : Matches a b) (n : Nat) (s : Flat.State) (last : Bool) :
    let h := opened s.pc .reset last
    let r := Prefix.run BranchArbitrary.bounded n s
    Prefix.Boundary BranchArbitrary.bounded n r ∧
      ∃ v events, State.pc v = r.state.pc ∧ List.length events = r.trace.length ∧
        ∀ lse dev,
          BranchOperands.drive a .sail lse dev r.trace.length s h = some (r.state,v,events) ∧
          BranchOperands.drive b .generated lse dev r.trace.length s h = some (r.state,v,events) :=
  BranchArbitrary.paired ok.1 ok.2.2.2 n s _ rfl

theorem reset (ok : Matches a b) (last : Bool) (pc : Nat) :
    let h : State := ⟨0,.call,false,false,last⟩
    let enter := fun (r : Result) => { r.state with pc }
    (step a profile64 h (.branch 0 .reset)).map enter = some (opened pc .reset last) ∧
    (step b profile64 h (.branch 0 .reset)).map enter = some (opened pc .reset last) := by
  obtain ⟨valid,hint,_,rfl⟩ := ok
  simp only [BranchHelper.step,plain (cfg := profile64) valid rfl rfl (x := 0) (by decide),
    bind,Option.bind_some,Option.pure_def,Option.map_some,hint,if_true]
  exact ⟨rfl,rfl⟩

/-- Compare the actual operand interpreters for all successful projected
trajectories ending in the caller PC. No target or branch plan is supplied. -/
theorem landing {img : Image} {i n : Nat} {x y : Machine} {o : Dispatch.Origin}
    (pair : Matches a b) (ok : Trajectory.run (projected o img) n i x = some y)
    (pos : 0 < n) (halt : y.1.pc = 0x340000000)
    (h : State) (start : h.pc = x.1.pc) :
    ∃ v events, State.pc v = 0x340000000 ∧ v.kind = .ret ∧
      ∀ extra lse dev,
        BranchOperands.drive a .sail lse dev n (layout img extra x) h =
          some (layout img extra y,v,events) ∧
        BranchOperands.drive b .generated lse dev n (layout img extra x) h =
          some (layout img extra y,v,events) := by
  obtain ⟨valid,hint,_,rfl⟩ := pair
  have fits : y.1.pc < 2^64 := by rw [halt]; decide
  obtain ⟨qs,_,_,all⟩ := transfer ok fits
  let empty : Memory := fun _ => none
  let off : Flat.State → Bool := fun _ => false
  obtain ⟨v,events,seen,pc,_⟩ := all a valid .sail off off empty h start
  have run (extra : Memory) (lse dev : Flat.State → Bool) (side : Dispatch.Origin) :
      BranchOperands.drive a side lse dev n (layout img extra x) h =
        some (layout img extra y,v,events) := by
    rw [BranchOperands.driveEq ok fits _ valid _ _ _ _ _ start]
    obtain ⟨_,_,same,_,live⟩ := all a valid side lse dev extra h start
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans seen))
    exact live
  have ret := BranchHalt.operandKind ok pos halt a valid (by simp [hint])
    .generated off off empty h start (run empty off off .generated)
  exact ⟨v,events,pc.trans halt,by simpa only [hint,if_true] using ret,
    fun e l d => ⟨run e l d .sail,run e l d .generated⟩⟩

def Retail (a b : Model) (last : Bool) : Prop :=
  RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
  ∃ t : Machine, ∃ v events, t.1.pc = 0x340000000 ∧ State.pc v = t.1.pc ∧ v.kind = .ret ∧
    ∀ extra : Memory,
      (∀ k, ¬ reserved k → (layout table extra t).bytes k = (boot extra).bytes k) ∧
      (∀ j : Fin 96, (layout table extra t).bytes (SailEntry.destination+j.val) =
        some (RetailResult.byteAt
          (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) j.val).toNat) ∧
      ∀ lse dev, let s := boot extra
        BranchOperands.drive a .sail lse dev 20069979 s (opened s.pc .reset last) =
          some (layout table extra t,v,events) ∧
        BranchOperands.drive b .generated lse dev 20069979 s (opened s.pc .reset last) =
          some (layout table extra t,v,events)

theorem retail (pair : Matches a b) (last : Bool) : Retail a b last := by
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨checked,r,stop,ran⟩ := Flat.retail
  have same (extra : Memory) : layout table extra u = layout table extra r :=
    Option.some.inj ((Flat.trajectory .sail ok extra).symm.trans (ran .sail extra).1)
  have halt : u.1.pc = 0x340000000 :=
    (congrArg Flat.State.pc (same (fun _ => none))).trans stop
  obtain ⟨v,events,pc,kind,all⟩ :=
    landing pair ok (by decide) halt (opened Trajectory.start.1.pc .reset last) rfl
  refine ⟨checked,u,v,events,halt,pc.trans halt.symm,kind,?_⟩
  intro extra
  refine ⟨?_,?_,all extra⟩
  · rw [same]; exact (ran .sail extra).2.1
  · rw [same]; exact (ran .sail extra).2.2

#print axioms arbitrary
#print axioms reset
#print axioms landing
#print axioms retail
end NiuePay.BranchTransfer
