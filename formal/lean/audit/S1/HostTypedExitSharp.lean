import HostTypedExitReady

/-! A retirement consumes one unit. Some schedules spend every
    worker unit before the last entry step. A smaller bound therefore
    fails on a reachable prefix. -/
namespace Makoto.S1.Tasks.Shutdown
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {r u v : Pool Q V} {n k : Nat} {x : V} {f : F} {out : State Q V F}

variable {entry : Q} {tag : Tag}

theorem positive (valid : r.tasks.Valid (fun _ _ => True)) (ok : Enabled m r x) :
    0 < live r := by
  obtain ⟨t,q,root,_⟩ := main ok
  have total := Bound.inside (h := r.tasks) (pay := fun _ => 1)
    (x := none) (valid.2 _ _ root).1.2
  rw [root] at total
  change _ + 1 = live r + 0 at total
  omega

theorem retireAll (ready : Ready m r)
    (fromStart : Reachable m (initial tag entry) (.running r))
    (stable : Stable m r x) (size : live r = n + 1) :
    ∃ u, Delay m n r u ∧ Alone u := by
  induction n generalizing r with
  | zero =>
    refine ⟨_,.nil,Classical.byContradiction fun busy => ?_⟩
    obtain ⟨u,one⟩ := oneMore ready busy
    have h := (retire ready (Selection.Terminal.Search.bounded fromStart) one).2
    have pos := positive (Selection.Terminal.Search.bounded (.step fromStart (stepOf one)))
      (stable u (.step .refl (stepOf one))).1
    omega
  | succ n ih =>
    have valid : r.tasks.Valid (fun _ _ => True) := Selection.Terminal.Search.bounded fromStart
    have busy : ¬Alone r := by
      intro idle
      have only := single (stable _ .refl).1 valid idle
      omega
    obtain ⟨u,one⟩ := oneMore ready busy
    obtain ⟨next,cost⟩ := retire ready valid one
    have move := stepOf one
    obtain ⟨v,path,last⟩ := ih next (.step fromStart move)
      (still stable (.step .refl move)) (by omega)
    exact ⟨v,.cons one path,last⟩

theorem sharp (ready : Ready m r) (fromStart : Reachable m (initial tag entry) (.running r))
    (stable : Stable m r x) : Ends m r x n ↔ live r ≤ n := by
  have pos := positive (Selection.Terminal.Search.bounded fromStart) (stable _ .refl).1
  rw [exactBound stable]
  constructor
  · intro absent
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨_,path,_⟩ := retireAll (n := live r - 1) ready fromStart stable (by omega)
    exact absent (shorter path (by omega))
  rintro le ⟨u,path⟩
  have count := delayCost ready fromStart path
  have left := positive (Selection.Terminal.Search.bounded (extend fromStart (reach path)))
    (stable u (reach path)).1
  omega

#print axioms positive
#print axioms retireAll
#print axioms sharp
end Makoto.S1.Tasks.Shutdown
