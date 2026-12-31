import HostTypedEntryGuard

/-! Distinguish a wrong size from a wrong byte. Every accepted
    size pair yields two real elements for the second clause. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
open Schema HostLive EchoLock Goal.Package
open Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {p : Schema.Program} {m : Meaning} {w : View} {v : Value}
    {e a b : Spec} {x y : Int} {j : Nat} {c : Clause} {s : Span}


variable {f : Func} {args : List Value} {i : Nat} {ids : List Nat}
    {cs : List Clause} {z : Image}


namespace PairInput

def startsZero (u : List Image) : Bool :=
  match u[0]? with
  | Option.some (Image.node (Label.int 0) []) => true
  | _ => false

theorem zero {u : List Image} : startsZero u = true ↔ u[0]? = some (.int 0) := by
  unfold startsZero
  split
  · rename_i hit
    exact ⟨fun _ => hit,fun _ => rfl⟩
  rename_i _ other
  exact ⟨fun h => by contradiction,fun h => False.elim (other h)⟩

def verdictAt (u v : List Image) : Option Nat :=
  if u.length = 4 ∧ v.length = 3 then
    if startsZero u = true ∧ startsZero v = true then none else some 1
  else some 0

def decision (p : Schema.Program) (m : Meaning) (w : View) (cs : List Clause) :
    Option Nat → Prop
  | none => Pass p m w cs
  | some i => Stop p m w cs i (.bool false)

theorem evaluatedAt {left right : List Clause} {A : Prop}
    (next : Next p m w (left ++ c :: right)) (passed : Pass p m w left)
    (ok : @mean m p w c.prop = judged A ∧ Refinements.ordinary c.prop = true) :
    ReadsAs p m w (expression c.prop) (judged A) := by
  obtain ⟨z,hit⟩ := next _ _ _ rfl passed
  rw [unchanged ok.2] at hit ⊢
  rwa [Specifications.Bounds.agrees hit,ok.1] at hit

theorem off {A : Prop} (no : ¬A) : judged A = .bool false := by simp [judged,no]

theorem classify (ok : scan cs = true) (ready : Next p m w cs) :
    decision p m w cs (verdictAt (w.cur 0).children (w.cur 1).children) := by
  unfold scan at ok
  split at ok <;> try contradiction
  rename_i l h
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp ok
  have empty : Pass p m w [] := by intro c mem; simp at mem
  have left := evaluatedAt (left := []) (c := l) (right := [h]) ready empty
    (joined s (fun _ test => length test) (fun _ test => length test))
  unfold verdictAt
  split
  · rename_i valid
    rw [show judged ((w.cur 0).children.length = 4 ∧ (w.cur 1).children.length = 3) =
      .bool true from judgedYes.mpr valid] at left
    have start : Pass p m w [l] := append empty left
    have hx : 0 < (w.cur 0).children.length := by omega
    have hy : 0 < (w.cur 1).children.length := by omega
    have one := List.getElem?_eq_getElem hx
    have two := List.getElem?_eq_getElem hy
    have right := evaluatedAt (left := [l]) (c := h) (right := []) ready start
      (joined t (fun _ test => first test one) (fun _ test => first test two))
    split
    · rename_i valid
      simp only [zero,one,two,Option.some.injEq] at valid
      have eq := judgedYes.mpr valid
      unfold Image.yes at eq
      rw [eq] at right
      exact append start right
    rename_i invalid
    simp only [zero,one,two,Option.some.injEq] at invalid
    rw [off invalid] at right
    exact ⟨[l],h,[],rfl,rfl,start,right,by intro contra; cases contra⟩
  rename_i invalid
  rw [off invalid] at left
  exact ⟨[],l,[h],rfl,rfl,empty,left,by intro contra; cases contra⟩

#print axioms off
#print axioms zero
#print axioms evaluatedAt
#print axioms classify
end PairInput
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
