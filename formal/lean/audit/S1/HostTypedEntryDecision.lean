import HostTypedEntryReady

/-! Absence of a successful evaluation is not a rejection. Produce
    the first actual result that differs from true, and show that
    its index and value are unique. -/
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


theorem append (start : Pass p m w cs) (last : ReadsAs p m w (expression c.prop) (.bool true)) :
    Pass p m w (cs ++ [c]) := by
  intro d h
  rcases List.mem_append.mp h with mem | mem
  · exact start d mem
  obtain rfl := List.mem_singleton.mp mem
  exact last

theorem decideFrom {xs ys : List Clause} (next : Next p m w cs)
    (div : cs = xs ++ ys) (hit : Pass p m w xs) :
    Pass p m w cs ∨ ∃ i z, Stop p m w cs i z := by
  induction ys generalizing xs with
  | nil => exact .inl (by simpa [div] using hit)
  | cons c tail ih =>
    obtain ⟨z,read⟩ := next xs c tail div hit
    by_cases ok : z = .bool true
    · exact ih (xs := xs ++ [c]) (by simpa using div) (append hit (ok ▸ read))
    exact .inr ⟨_,_,xs,c,tail,div,rfl,hit,read,ok⟩

theorem verdict (next : Next p m w cs) : Pass p m w cs ∨ ∃ i z, Stop p m w cs i z :=
  decideFrom (xs := []) (ys := cs) next rfl (by intro c mem; simp at mem)

theorem excluded (good : Pass p m w cs) (bad : Stop p m w cs i z) : False := by
  obtain ⟨left,c,right,rfl,_,_,read,ne⟩ := bad
  exact ne (Specifications.Bounds.determined read (good c (List.mem_append_right _ List.mem_cons_self)))

theorem position {left right : List Clause} (eq : cs = left ++ c :: right) :
    cs[left.length]? = some c := by simp [eq]

theorem earlier {j : Nat} {y : Image} (bad : Stop p m w cs i z) (other : Stop p m w cs j y) :
    j ≤ i := by
  obtain ⟨left,c,right,div,rfl,_,read,ne⟩ := bad
  obtain ⟨xs,d,ys,parts,rfl,seen,_⟩ := other
  apply Nat.le_of_not_gt
  intro lt
  have atLeft := position div
  rw [parts,List.getElem?_append_left lt] at atLeft
  exact ne (Specifications.Bounds.determined read (seen c (List.mem_of_getElem? atLeft)))

theorem unique {j : Nat} {y : Image} (bad : Stop p m w cs i z) (other : Stop p m w cs j y) :
    i = j ∧ z = y := by
  have eq := Nat.le_antisymm (earlier other bad) (earlier bad other)
  refine ⟨eq,?_⟩
  obtain ⟨left,c,right,div,rfl,_,read,_⟩ := bad
  obtain ⟨xs,d,ys,parts,rfl,_,hit,_⟩ := other
  have atLeft := position div
  rw [eq,position parts] at atLeft
  cases atLeft
  exact Specifications.Bounds.determined read hit

#print axioms append
#print axioms decideFrom
#print axioms verdict
#print axioms excluded
#print axioms position
#print axioms earlier
#print axioms unique
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
