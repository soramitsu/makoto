import HostTypedGroupMeaning

/-! Track positive guards and let-bound smaller values independently
    for every local. Rebinding under patterns and quantifiers forgets
    information about bound variables but keeps local facts. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev State := Nat → Facts

def initial : State := fun _ => .start false
def clear (s : State) : State := fun k => .start (s k).armed
def bind (s : State) (i : Nat) (a : Spec) : State := fun k => (s k).bind k i a
def arm (s : State) (e : Spec) (yes : Bool) : State :=
  fun k => {s k with armed := (s k).armed || guarded k yes e}

structure Scope (p : Schema.Program) (i : Nat) (xs : List Image)
    (s : State) (v : View) : Prop where
  source : ∃ f, p.specFns[i]? = some f ∧ v.cur = (View.given f xs).cur
  old : v.old = v.cur
  pos : ∀ k, (s k).armed → 0 < size (v.cur k)
  limits : ∀ k, Limits v k (s k).small

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}
variable {u : Scheme} {s : State} {f : SpecFn}

theorem Scope.root (hit : p.specFns[i]? = some g) (xs : List Image) :
    Scope p i xs initial (.given g xs) :=
  ⟨⟨g,hit,rfl⟩,rfl,fun _ bad => by contradiction,fun _ _ bad => by contradiction⟩

theorem Scope.branch {yes : Bool} (h : Scope p i xs s v)
    (test : (@mean M p v e).yes ↔ yes = true) :
    Scope p i xs (arm s e yes) v :=
  ⟨h.source,h.old,fun k hit => positive hit (h.pos k) test,h.limits⟩

theorem Scope.letBound (h : Scope p i xs s v) (l : Nat) (e : Spec) :
    Scope p i xs (bind s l e) (v.bind l (@mean M p v e)) :=
  ⟨h.source,h.old,h.pos,fun k => extendLimits (h.pos k) (h.limits k) l e⟩

theorem Scope.before (h : Scope p i xs s v) :
    Scope p i xs s {v with cur := v.old} := by
  have eq : {v with cur := v.old} = v := by
    have old := h.old
    cases v
    simpa using old
  rw [eq]
  exact h

theorem Scope.reset (h : Scope p i xs s v) : Scope p i xs (clear s) v :=
  ⟨h.source,h.old,h.pos,fun _ _ bad => by contradiction⟩

theorem Scope.enter (h : Scope p i xs (clear s) v) (l : Nat) (d : Image) :
    Scope p i xs (clear s) (v.bind l d) :=
  ⟨h.source,h.old,h.pos,fun _ _ bad => by contradiction⟩

theorem Scope.pattern (h : Scope p i xs (clear s) v) (on : Ty) (d : Image) (pat : SpecPattern) :
    Scope p i xs (clear s) (v.names p on d pat) := by
  have parts (k : Nat) (bs : List (Option Binder)) (j : Nat) :
      Scope p i xs (clear s) (v.parts p on k d bs j) := by
    induction bs generalizing j v with
    | nil => exact h
    | cons b _ ih =>
      cases b with
      | none => exact ih h _
      | some _ => exact ih (h.enter _ _) _
  unfold View.names
  split
  · exact parts _ _ _
  exact h

#print axioms Scope.root
#print axioms Scope.branch
#print axioms Scope.letBound
#print axioms Scope.pattern
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
