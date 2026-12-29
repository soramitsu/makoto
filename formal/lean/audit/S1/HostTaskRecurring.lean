import HostTaskSustained

/-! One live task increments its state forever. A one-step check at
    the invariant suffices for all its prefixes. A return, fault,
    missing response or blocked self-join must not pass that check. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search.Renew
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {b : Answers Q V F}
    {x y : State Q V F} {r : Pool Q V} {n : Nat} {test : V → Bool} {cut : Pool Q V → Bool}


namespace Counter

def machine : Machine Nat Nat Nat := ⟨fun x => .next (x+1),fun _ => Nat.add⟩

def again (r : Pool Nat Nat) : Bool :=
  r.tasks.next == 2 && (r.tasks.read 0).isNone && match r.tasks.read 1 with
    | some (.live ..) => true
    | _ => false

theorem restarts : Closed machine closed (fun _ => false) again := by
  intro r _ found
  simp only [again,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at found
  obtain ⟨⟨len,blank⟩,live⟩ := found
  split at live <;> try contradiction
  next tag q task =>
    refine ⟨0,?_⟩
    rw [segment,len,show List.range 2 = [0,1] by rfl]
    simp [turns,task,blank,alternatives,machine,direct,every,segment,again,
      Pool.resume,Table.put,len]

theorem runs {y : State Nat Nat Nat} (path : Reachable machine (initial 0 0) y) :
    Safe machine (fun _ => false) y :=
  allPrefixes (n := 1) exactClosed restarts rfl path

theorem unbounded {r : Pool Nat Nat} {tag q : Nat} (live : r.tasks.read 1 = some (.live tag q))
    (n : Nat) : ¬ Bound.finishes machine (fun _ => True) n (.running r) := by
  induction n generalizing r q with
  | zero => simp [Bound.finishes]
  | succ n ih =>
    intro done
    have advance : Step machine (.running r) (.running (r.resume 1 tag (q+1))) :=
      .schedule live .next
    exact ih (q := q+1) (r := r.resume 1 tag (q+1)) (by simp [Pool.resume,Table.put])
      (done.2 _ advance)

def altered (a : Action Nat Nat Nat) : Machine Nat Nat Nat := {machine with dispatch := fun _ => a}

theorem controls :
    let check := fun a => segment (altered a) closed (fun _ => false) again 1 (initial 0 0)
    check (.fault 13) = some false ∧ check (.ret 0) = some false ∧
    check (.host (fun _ => True) id) = none ∧ check (.join 1 0 id) = some false ∧
    check (.spawn 1 1 (fun _ => 0)) = some false ∧
    ¬ Closed (altered (.fault 13)) closed (fun _ => false) again := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro bad
  have path := allPrefixes (i := 0) (q := 0) (n := 0) exactClosed bad rfl .refl
  rcases path.2 with ⟨_,eq,_⟩|⟨_,go⟩
  · contradiction
  have next := nextReady exactClosed bad (renew bad (start _ _) (n := 0) rfl) go
  cases go with
  | schedule _ fire =>
    cases fire
    exact faultFree (valid exactClosed next) rfl

end Counter

#print axioms Counter.restarts
#print axioms Counter.runs
#print axioms Counter.unbounded
#print axioms Counter.controls
end Makoto.S1.Tasks.Selection.Terminal.Search.Renew
