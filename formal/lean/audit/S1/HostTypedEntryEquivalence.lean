import HostTypedEntryDecision

/-! On a well-typed input the guarded evaluation is equivalent to
    the actual precondition, even for a call that will not return. -/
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


theorem passing (ok : Refinements.body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f args) (pre : Refinements.Precondition m p f args)
    (order : Ordered p m (before args) f.requires) : Pass p m (before args) f.requires := by
  intro d mem
  by_cases plain : Refinements.ordinary d.prop = true
  · obtain ⟨left,right,eq⟩ := List.append_of_mem mem
    have known : Passed p m (before args) left := by
      intro e inside _ regular
      have required := pre.2 e (by rw [eq]; exact List.mem_append_left _ inside)
      rw [if_pos regular] at required
      exact required
    have yes := pre.2 d mem
    rw [if_pos plain] at yes
    have read := order left d right eq known
    change @mean m p (before args) d.prop = .bool true at yes
    rw [yes] at read
    rwa [unchanged plain]
  obtain ⟨v,found,_,_,hit⟩ := Refinements.incoming ok idx good pre d mem (by simpa using plain)
  have required := pre.2 d mem
  rw [if_neg plain] at required
  exact localOrder required.1 plain (by simp [before,inputs,found]) hit

theorem necessary (ok : Refinements.body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f args) (short : Goal.Within p f args)
    (passed : Pass p m (before args) f.requires) : Refinements.Precondition m p f args := by
  refine ⟨short,?_⟩
  intro d mem
  have hit := passed d mem
  split
  · rename_i plain
    rw [unchanged plain] at hit
    exact (Specifications.Bounds.agrees hit).symm
  rename_i special
  obtain ⟨shape,a,b,found,read⟩ := record (m := m) ok idx good mem special
  have eq := Specifications.Bounds.determined read hit
  refine ⟨shape,?_⟩
  rw [found,Option.getD_some,Refinements.reads shape]
  simpa [Image.bool] using eq

theorem rejected (ok : Refinements.body p ids i f = true) (idx : p.fns[i]? = some f)
    (good : Static.Admissible p f args) (short : Goal.Within p f args)
    (order : Ordered p m (before args) f.requires) :
    ¬Refinements.Precondition m p f args ↔ ∃ i z, Stop p m (before args) f.requires i z := by
  constructor
  · intro failed
    exact (verdict (ready ok idx good order)).resolve_left (fun yes => failed (necessary ok idx good short yes))
  rintro ⟨_,_,stop⟩ pre
  exact excluded (passing ok idx good pre order) stop

#print axioms passing
#print axioms necessary
#print axioms rejected
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
