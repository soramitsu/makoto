import BranchHalt

/-! Compare the extracted operand machines at every cut of a successful
trajectory. A pair shares the same branch-helper revision. Across revisions
the raw kind may disagree, even when all announcements agree. -/
namespace NiuePay.BranchPrefixes
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (layout boot)
open Trajectory.RetailTrajectory (table)
open RetailDecode (Memory)
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

variable {o : Origin} {img : Image} {i n k : Nat} {x y : Machine}

theorem cut (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) (le : k ≤ n) :
    ∃ u, Trajectory.run (projected o img) k i x = some u ∧ u.1.pc < 2^64 := by
  induction k generalizing n i x with
  | zero => exact ⟨x,rfl,bound ok fits⟩
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
      obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨v,ran,small⟩ := ih rest (Nat.le_of_succ_le_succ le)
      refine ⟨v,?_,small⟩
      change (projected o img i x).bind (Trajectory.run (projected o img) k (i+1)) = some v
      rw [edge]
      exact ran

theorem count {rs : List Request} {s t : State} {ev : List (Option Nat)}
    (ran : BranchHelper.run original profile64 rs s = some (t,ev)) : ev.length = rs.length := by
  induction rs generalizing s ev with
  | nil =>
    rw [BranchHelper.run] at ran
    cases ran
    rfl
  | cons r rs ih =>
    rw [BranchHelper.run] at ran
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨v,_,⟨u,es⟩,rest,eq⟩ := ran
    cases eq
    exact congrArg Nat.succ (ih rest)

/-- The flat state and announcement list are common to all four runs.
Each matched pair also shares its entire branch state. The initial reset
is deliberately excluded from the cross-revision visibility relation. -/
def Paired (img : Image) (x : Machine) (k : Nat) (last : Bool) : Prop :=
  ∃ u : Machine, ∃ v z : State, ∃ events : List (Option Nat),
    events.length = k ∧ v.pc = u.1.pc ∧ z.pc = u.1.pc ∧
    (0 < k → Visible v z) ∧
    ∀ (extra : Memory) lse dev, let s := layout img extra x
      BranchOperands.drive prior .sail lse dev k s (opened s.pc .call last) =
        some (layout img extra u,v,events) ∧
      BranchOperands.drive original .generated lse dev k s (opened s.pc .call last) =
        some (layout img extra u,v,events) ∧
      BranchOperands.drive recent .sail lse dev k s (opened s.pc .reset last) =
        some (layout img extra u,z,events) ∧
      BranchOperands.drive candidate .generated lse dev k s (opened s.pc .reset last) =
        some (layout img extra u,z,events)

theorem paired (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) (le : k ≤ n) (last : Bool) : Paired img x k last := by
  by_cases pos : 0 < k
  · obtain ⟨u,part,small⟩ := cut ok fits le
    obtain ⟨qs,len,normal,all⟩ := transfer part small
    have nonempty : qs ≠ [] := by
      intro empty
      rw [empty,List.length_nil] at len
      exact Nat.ne_of_lt pos len
    obtain ⟨v,z,events,old,new,vis⟩ := afterReset x.1.pc last qs nonempty normal
    have identify (m : Model) (valid : Valid m) (a : Origin) (kind : Kind)
        (t : State) (observed : BranchHelper.run m profile64 qs (opened x.1.pc kind last) =
          some (t,events)) :
        t.pc = u.1.pc ∧ ∀ extra lse dev,
          BranchOperands.drive m a lse dev k (layout img extra x) (opened x.1.pc kind last) =
            some (layout img extra u,t,events) := by
      have result (extra : Memory) (lse dev : Flat.State → Bool) := by
        exact all m valid a lse dev extra (opened x.1.pc kind last) rfl
      constructor
      · obtain ⟨_,_,seen,pc,_⟩ := result (fun _ => none) (fun _ => false) (fun _ => false)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans observed))
        exact pc
      intro extra lse dev
      obtain ⟨_,_,seen,_,ran⟩ := result extra lse dev
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans observed))
      rw [BranchOperands.driveEq part small m valid a lse dev extra _ rfl]
      exact ran
    have left := identify _ originalValid .generated _ _ old
    have right := identify _ recentValid .sail _ _ new
    refine ⟨u,v,z,events,(count old).trans len,left.1,right.1,fun _ => vis,?_⟩
    intro extra lse dev
    exact ⟨(identify _ priorValid .sail _ v (archived.symm ▸ old)).2 extra lse dev,
      left.2 extra lse dev, right.2 extra lse dev,
      (identify _ candidateValid .generated _ z (adjusted ▸ new)).2 extra lse dev⟩
  · have zero : k = 0 := Nat.eq_zero_of_not_pos pos
    subst k
    exact ⟨x,opened x.1.pc .call last,opened x.1.pc .reset last,[],rfl,rfl,rfl,
      fun h => False.elim ((Nat.lt_irrefl 0) h),fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem retail (le : k ≤ 20069979) (last : Bool) :
    Paired table Trajectory.start k last := by
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨_,r,stop,ran⟩ := Flat.retail
  have same : layout table (fun _ => none) u = layout table (fun _ => none) r :=
    Option.some.inj ((Flat.trajectory .sail ok _).symm.trans (ran .sail _).1)
  have halt : u.1.pc = 0x340000000 := (congrArg Flat.State.pc same).trans stop
  exact paired ok (by rw [halt]; decide) le last

#print axioms cut
#print axioms count
#print axioms paired
#print axioms retail
end NiuePay.BranchPrefixes
