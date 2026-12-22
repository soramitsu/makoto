import TrajectoryLayout

/-! Recover the actual instruction effect at an arbitrary proper prefix.
Confinement concerns even idempotent writes. Inspecting only the final
output would fail to exclude transient writes to unrelated bytes. -/
namespace NiuePay.Trajectory.Flat
open RetailDecode (Memory Effect Transfer)
open SailEntry (destination)
open RetailTraceData (pages)
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

def Allowed (i : Nat) (e : Effect) : Prop :=
  ∀ a : Transfer, e.data = some a → a.store = true →
    (base ≤ a.address ∧ a.address+a.bytes ≤ base+4096) ∨
    (20069945 ≤ i ∧ i < 20069979 ∧ destination ≤ a.address ∧ a.address+a.bytes ≤ destination+96)

variable {img : Image} {n i : Nat} {s t : Machine} {o : Dispatch.Origin}

theorem restrict {e : Effect} (h : retire i s e = some t) : Allowed i e := by
  intro a data st
  simp only [retire,data,st,if_true] at h
  split at h
  · exact Or.inl (by assumption)
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp r
  simp only [guard] at g
  split at g
  · exact Or.inr (by assumption)
  contradiction

theorem cutRun {f : Next} (ok : run f n i s = some t) (j : Nat) (lt : j < n) :
    ∃ u v, run f j i s = some u ∧ f (i+j) u = some v := by
  induction j generalizing n i s with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change (f i s).bind (run f n (i+1)) = some t at ok
      obtain ⟨u,first,_⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨s,u,rfl,first⟩
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      change (f i s).bind (run f n (i+1)) = some t at ok
      obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x,y,lead,edge⟩ := ih rest (by omega)
      refine ⟨x,y,?_,by rw [show i+j.succ = i+1+j by omega]; exact edge⟩
      change (f i s).bind (run f j (i+1)) = some x
      rw [first]
      exact lead

theorem frame (img : Image) (extra : Memory) (s t : Machine) (a : Nat)
    (outside : ¬ reserved a) :
    (layout img extra s).bytes a = (layout img extra t).bytes a := by
  unfold reserved at outside
  simp only [layout,bytes,if_neg (not_or.mp outside).1,if_neg (not_or.mp outside).2]

theorem confined (ok : run (projected o img) n 0 s = some t) (j : Nat) (lt : j < n) :
    ∃ u e, Allowed j e ∧ ∀ origin extra,
      advance origin j (layout img extra s) = some (layout img extra u) ∧
      effect origin (layout img extra u) = some e ∧
      ∀ a, ¬ reserved a → (layout img extra u).bytes a = (layout img extra s).bytes a := by
  obtain ⟨u,v,lead,edge⟩ := cutRun ok j lt
  rw [Nat.zero_add] at edge
  obtain ⟨e,safe,effects⟩ := retired edge
  exact ⟨u,e,restrict safe,fun origin extra =>
    ⟨trajectory origin lead extra,effects origin extra,frame img extra u s⟩⟩

#print axioms restrict
#print axioms cutRun
#print axioms frame
#print axioms confined
end NiuePay.Trajectory.Flat
