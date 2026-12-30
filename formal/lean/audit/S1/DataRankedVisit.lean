import DataRankedGuard

/-! Traverse calls under all of the expression constructors handled
    by the specification model. Binder scopes can change the bound
    variables but preserve the selected parameter and its old value. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

mutual
def visit (p : Program) (u : Plan) (i : Nat) (facts : Facts) : Spec → Bool
  | ⟨.If c a b,_,_⟩ => visit p u i facts c &&
      visit p u i { facts with armed := facts.armed || guarded (u.key i) true c } a &&
      visit p u i { facts with armed := facts.armed || guarded (u.key i) false c } b
  | ⟨.Call j args,_,_⟩ => scanArgs p u i facts args &&
      (prior p u i j || facts.armed && descends p u i j facts.small args)
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Some a,_,_⟩
  | ⟨.Field a _,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.Repeat a _,_,_⟩
  | ⟨.Tag a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => visit p u i facts a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
  | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ =>
    visit p u i facts a && visit p u i facts b
  | ⟨.Let k a b,_,_⟩ =>
    visit p u i facts a && visit p u i (facts.bind (u.key i) k.id a) b
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    visit p u i facts a && visit p u i facts b && visit p u i facts c
  | ⟨.Array es,_,_⟩ | ⟨.SeqLit es,_,_⟩ | ⟨.Struct _ es,_,_⟩
  | ⟨.Variant _ _ es,_,_⟩ => scanArgs p u i facts es
  | ⟨.Match a arms,_,_⟩ => visit p u i facts a && scanArms p u i facts.armed arms
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ =>
    scanBounds p u i facts.armed bs && visit p u i (.start facts.armed) a
  | e => says (prior p u i) e
def scanArgs (p : Program) (u : Plan) (i : Nat) (facts : Facts) : List Spec → Bool
  | [] => true
  | x::xs => visit p u i facts x && scanArgs p u i facts xs
def scanArms (p : Program) (u : Plan) (i : Nat) (armed : Bool) : List SpecArm → Bool
  | [] => true
  | ⟨_,a⟩::rest => visit p u i (.start armed) a && scanArms p u i armed rest
def scanBounds (p : Program) (u : Plan) (i : Nat) (armed : Bool) : List Binder → Bool
  | [] => true
  | ⟨_,_,_,some (lo,hi)⟩::bs =>
    visit p u i (.start armed) lo && visit p u i (.start armed) hi && scanBounds p u i armed bs
  | ⟨_,_,_,none⟩::bs => scanBounds p u i armed bs
end

def scan (p : Program) (u : Plan) (i : Nat) (armed : Bool) (e : Spec) : Bool :=
  visit p u i (.start armed) e

def recognized (p : Program) (u : Plan) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => scan p u i false f.body

structure Scope (p : Program) (u : Plan) (i : Nat) (xs : List Image) (facts : Facts)
    (v : View) : Prop where
  ranked : (u.rank p).measure i xs = size (v.cur (u.key i))
  pos : facts.armed → 0 < size (v.cur (u.key i))
  old : v.old = v.cur
  limits : Limits v (u.key i) facts.small

variable {p : Program} {u : Plan} {i : Nat} {xs : List Image} {v : View}
    {armed : Bool} {facts : Facts}

theorem Scope.enter (h : Scope p u i xs (.start armed) v) (k : Nat) (x : Image) :
    Scope p u i xs (.start armed) (v.bind k x) :=
  ⟨h.ranked,h.pos,h.old,fun _ bad => by contradiction⟩

theorem Scope.reset (h : Scope p u i xs facts v) :
    Scope p u i xs (.start facts.armed) v :=
  ⟨h.ranked,h.pos,h.old,fun _ bad => by contradiction⟩

theorem Scope.letBound {M : Meaning} (h : Scope p u i xs facts v) (k : Nat) (e : Spec) :
    Scope p u i xs (facts.bind (u.key i) k e) (v.bind k (@mean M p v e)) :=
  ⟨h.ranked,h.pos,h.old,extendLimits h.pos h.limits _ _⟩

theorem Scope.before (h : Scope p u i xs facts v) :
    Scope p u i xs facts {v with cur := v.old} := by
  have eq : {v with cur := v.old} = v := by
    have old := h.old
    cases v
    simpa using old
  rw [eq]
  exact h

theorem Scope.pattern (h : Scope p u i xs (.start armed) v) (on : Ty) (d : Image) (pat : SpecPattern) :
    Scope p u i xs (.start armed) (v.names p on d pat) := by
  have parts (k : Nat) (bs : List (Option Binder)) (j : Nat) :
      Scope p u i xs (.start armed) (v.parts p on k d bs j) := by
    induction bs generalizing j v with
    | nil => exact h
    | cons b bs ih =>
      cases b with
      | none => exact ih h _
      | some b => exact ih (h.enter _ _) _
  unfold View.names
  split
  · exact parts _ _ _
  · exact h

theorem Scope.branch {e : Spec} {yes : Bool} {M : Meaning} (h : Scope p u i xs facts v)
    (hit : (@mean M p v e).yes ↔ yes = true) :
    Scope p u i xs {facts with armed := facts.armed || guarded (u.key i) yes e} v :=
  ⟨h.ranked,fun g => positive g h.pos hit,h.old,h.limits⟩

#print axioms Scope.pattern
#print axioms Scope.branch
#print axioms Scope.letBound
end Makoto.S1.Raw.Full.Goal.Ranked
