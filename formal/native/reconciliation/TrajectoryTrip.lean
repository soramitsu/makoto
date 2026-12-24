import TrajectoryBridges

/-! Keep the arithmetic on indices separate from reduction of the
interpreter when elaborating a proof covering millions of steps. -/
namespace NiuePay.Trajectory
set_option autoImplicit false

structure Trip (img : Image) (n i : Nat) (s t : Machine) : Prop where
  exactRun : run (cpu img) n i s = some t

variable {img : Image} {n m i : Nat} {s t u : Machine}

theorem Trip.join (a : Trip img n i s t) (b : Trip img m (i+n) t u) :
    Trip img (n+m) i s u :=
  ⟨continueRun a.exactRun b.exactRun⟩

theorem bridge (img : Image) (h : run outside n i s = some t) : Trip img n i s t :=
  ⟨fromCaller img h⟩

theorem segment {a b : Frame} (i : Nat) (h : Runs imageCode img n a b) :
    Trip img n i (point a) (point b) :=
  ⟨fromVector i h⟩

theorem arrive {pc out : Nat} (a : Trip img n i s t)
    (h : (run outside m (i+n) t).map (fun y => (y.1.pc,y.2)) = some (pc,out)) :
    (run (cpu img) (n+m) i s).map (fun y => (y.1.pc,y.2)) = some (pc,out) := by
  obtain ⟨y,e,r⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨y,(a.join (bridge img e)).exactRun,r⟩

#print axioms Trip.join
#print axioms arrive
end NiuePay.Trajectory
