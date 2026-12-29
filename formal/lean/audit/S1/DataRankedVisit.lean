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
def scan (p : Program) (u : Plan) (i : Nat) (armed : Bool) : Spec → Bool
  | ⟨.If c a b,_,_⟩ => scan p u i armed c &&
      scan p u i (armed || guarded (u.key i) true c) a &&
      scan p u i (armed || guarded (u.key i) false c) b
  | ⟨.Call j args,_,_⟩ => scanArgs p u i armed args &&
      (prior p u i j || armed && descends p u i j args)
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Some a,_,_⟩
  | ⟨.Field a _,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.Repeat a _,_,_⟩
  | ⟨.Tag a,_,_⟩ | ⟨.Machine _ _ [a],_,_⟩ => scan p u i armed a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
  | ⟨.SeqIndex a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ | ⟨.Let _ a b,_,_⟩ =>
    scan p u i armed a && scan p u i armed b
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    scan p u i armed a && scan p u i armed b && scan p u i armed c
  | ⟨.Array es,_,_⟩ | ⟨.SeqLit es,_,_⟩ | ⟨.Struct _ es,_,_⟩
  | ⟨.Variant _ _ es,_,_⟩ => scanArgs p u i armed es
  | ⟨.Match a arms,_,_⟩ => scan p u i armed a && scanArms p u i armed arms
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ =>
    scanBounds p u i armed bs && scan p u i armed a
  | e => says (prior p u i) e
def scanArgs (p : Program) (u : Plan) (i : Nat) (armed : Bool) : List Spec → Bool
  | [] => true
  | x::xs => scan p u i armed x && scanArgs p u i armed xs
def scanArms (p : Program) (u : Plan) (i : Nat) (armed : Bool) : List SpecArm → Bool
  | [] => true
  | ⟨_,a⟩::rest => scan p u i armed a && scanArms p u i armed rest
def scanBounds (p : Program) (u : Plan) (i : Nat) (armed : Bool) : List Binder → Bool
  | [] => true
  | ⟨_,_,_,some (lo,hi)⟩::bs =>
    scan p u i armed lo && scan p u i armed hi && scanBounds p u i armed bs
  | ⟨_,_,_,none⟩::bs => scanBounds p u i armed bs
end

def recognized (p : Program) (u : Plan) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => scan p u i false f.body

structure Scope (p : Program) (u : Plan) (i : Nat) (xs : List Image) (armed : Bool)
    (v : View) : Prop where
  ranked : (u.rank p).measure i xs = size (v.cur (u.key i))
  pos : armed → 0 < size (v.cur (u.key i))
  old : v.old = v.cur

variable {p : Program} {u : Plan} {i : Nat} {xs : List Image} {v : View} {armed : Bool}

theorem Scope.enter (h : Scope p u i xs armed v) (k : Nat) (x : Image) :
    Scope p u i xs armed (v.bind k x) := ⟨h.ranked,h.pos,h.old⟩

theorem Scope.before (h : Scope p u i xs armed v) :
    Scope p u i xs armed {v with cur := v.old} := by
  exact ⟨by simpa [h.old] using h.ranked,by simpa [h.old] using h.pos,rfl⟩

theorem Scope.pattern (h : Scope p u i xs armed v) (on : Ty) (d : Image) (pat : SpecPattern) :
    Scope p u i xs armed (v.names p on d pat) := by
  have parts (k : Nat) (bs : List (Option Binder)) (j : Nat) :
      Scope p u i xs armed (v.parts p on k d bs j) := by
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

theorem Scope.branch {e : Spec} {yes : Bool} {M : Meaning} (h : Scope p u i xs armed v)
    (hit : (@mean M p v e).yes ↔ yes = true) :
    Scope p u i xs (armed || guarded (u.key i) yes e) v :=
  ⟨h.ranked,fun g => positive g h.pos hit,h.old⟩

#print axioms Scope.pattern
#print axioms Scope.branch
end Makoto.S1.Raw.Full.Goal.Ranked
