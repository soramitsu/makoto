import DataCallGuardControl
import DataCallGuardResume

/-! Maintain all observed inequalities at once. A potential write
    invalidates every fact that names the slot. Reintroducing it uses
    the result of a fresh Core comparison in the changed store. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

def Valid (m : Store) (pairs : List (Nat × Nat)) : Prop :=
  ∀ q ∈ pairs, Distinct m q.1 q.2

def prune (writes : List Nat) (pairs : List (Nat × Nat)) :=
  pairs.filter fun q => decide (q.1 ∉ writes ∧ q.2 ∉ writes)

def learn (pairs : List (Nat × Nat)) (i j h : Nat) (positive taken : Bool) :=
  let rest := prune (touched (compare h i j positive)) pairs
  if taken = positive then (i,j) :: rest else rest

theorem retained {writes : List Nat} {q : Nat × Nat} :
    q ∈ prune writes pairs ↔ q ∈ pairs ∧ q.1 ∉ writes ∧ q.2 ∉ writes := by
  simp [prune]

theorem localStep (prior : Valid s.live.store pairs) (ordinary : localAction a)
    (ran : perform p s a = .ok d) : Valid d.data.live.store (prune (touched a) pairs) := by
  intro q hit
  obtain ⟨old,left,right⟩ := retained.mp hit
  exact unchangedSlots (prior q old) ran ordinary left right

theorem refreshed (prior : Valid s.live.store pairs) (left : i ≠ h) (right : j ≠ h)
    (test : perform p s (compare h i j positive) = .ok d)
    (ran : perform p d.data (.If (.Copy h) yes no) = .ok e) :
    Valid e.data.live.store (learn pairs i j h positive e.advice.condition) := by
  have known := (compared left right test).2
  have stable := localStep prior (by trivial : localAction (compare h i j positive)) test
  obtain ⟨taken,flag,value,same⟩ := branch ran
  rw [same,flag]
  unfold learn
  dsimp only
  split
  · rename_i eq
    subst taken
    exact List.forall_mem_cons.mpr ⟨known value,stable⟩
  · exact stable

theorem immediateCall (prior : Valid s.live.store pairs)
    (direct : p.fns[k]? = some g) (empty : g.body = none)
    (ran : perform p s (.Call dst (.Fn k) xs gs) = .ok d) :
    Valid d.data.live.store (prune (dst.toList ++ xs.flatMap claimed) pairs) := by
  intro q hit
  obtain ⟨old,left,right⟩ := retained.mp hit
  have kept : keeps p q.1 q.2 dst k xs = true := by simp [keeps,direct,empty,left,right]
  exact (carried (prior q old) kept ran).2

theorem restored (prior : Valid s.live.store pairs)
    (ok : call p s dst k xs gs = .ok d)
    (path : Live machine engine p f b n c d.data z t) (back : t.saved.length = s.saved.length)
    (first : ∀ r y a, r < n → Live machine engine p f b r c d.data y a →
      a.saved.length ≠ s.saved.length) :
    Valid t.live.store (prune (dst.toList ++ xs.flatMap claimed) pairs) := by
  intro q hit
  obtain ⟨old,left,right⟩ := retained.mp hit
  exact Suspension.firstReturn (prior q old) left right ok path back first

def facts (pairs : List (Nat × Nat)) := pairs.map fun q => claim q.1 q.2

theorem justified [Meaning] {st : Static.St} (model : Static.Models p f st m)
    (typed : ∀ q ∈ pairs, Word f q.1 ∧ Word f q.2) (ok : Valid m pairs)
    (args : List Arg) : ∀ x ∈ facts pairs, x.holds p (valuation f m args) := by
  intro x mem
  obtain ⟨q,hit,rfl⟩ := List.mem_map.mp mem
  exact trueAt model (typed q hit).1 (typed q hit).2 (ok q hit) args

#print axioms retained
#print axioms localStep
#print axioms refreshed
#print axioms immediateCall
#print axioms restored
#print axioms justified
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
