import HostHeapForkBranch

/-! Check every pattern and every arm. Keep the incoming static facts
    after reading the scrutinee separate from those available after a
    specific match binds its payload. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Across (Scan)
abbrev Results := List (Static.St × Cost)

def arms (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St)
    (moved : Bool) (ty : Schema.Ty) : List SwitchArm → Option Results
  | [] => some []
  | x::xs => do
    let start ← Static.arrive p f moved ty st x.pattern
    let result ← visit f start x.body
    return result :: (← arms p visit f st moved ty xs)

def largest : Results → Cost
  | [] => ⟨0,0,0⟩
  | (_,a)::xs =>
    let h := largest xs
    ⟨max a.ticks h.ticks,max a.draws h.draws,max a.extra h.extra⟩

def overhead (all : Results) : Cost := {(largest all) with ticks := (largest all).ticks+1}

def switched (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St)
    (op : Schema.Operand) (choices : List SwitchArm) : Option (Static.St × Cost) := do
  guard (Calls.gentle f (.Switch op choices) = true)
  let (ty,u) ← Static.operand p f st op
  guard (Static.exhaustive p ty (choices.map (·.pattern)) = true)
  let moved := match op with | .Move _ => true | _ => false
  let all ← arms p visit f u moved ty choices
  let z ← Static.meet (all.map (·.1))
  return (z,overhead all)

variable {p : Schema.Program} {f : Func} {st : Static.St} {visit : Scan}
    {xs : List SwitchArm} {ty : Schema.Ty} {moved : Bool} {all : Results}

theorem armAt (checked : arms p visit f st moved ty xs = some all)
    (i : Nat) (x : SwitchArm) (found : xs[i]? = some x) :
    ∃ start z cost, Static.arrive p f moved ty st x.pattern = some start ∧
      visit f start x.body = some (z,cost) ∧ (z,cost) ∈ all := by
  induction xs generalizing i all with
  | nil => simp at found
  | cons h xs ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists] at checked
    obtain ⟨start,tested,z,cost,body,tail,rest,rfl⟩ := checked
    cases i with
    | zero =>
      simp at found
      subst h
      exact ⟨start,z,cost,tested,body,by simp⟩
    | succ i =>
      obtain ⟨s,t,c,selected,run,member⟩ := ih rest i (by simpa using found)
      exact ⟨s,t,c,selected,run,by simp [member]⟩

theorem upper {z : Static.St} {a : Cost} (inside : (z,a) ∈ all) :
    a.ticks+1 ≤ (overhead all).ticks ∧ a.extra ≤ (overhead all).extra ∧
      a.draws ≤ (overhead all).draws := by
  simp only [overhead]
  induction all with
  | nil => contradiction
  | cons h tail ih =>
    obtain ⟨s,c⟩ := h
    simp only [largest]
    rcases List.mem_cons.mp inside with eq|rest
    · cases eq; omega
    · have := ih rest;omega

theorem counted (checked : arms p visit f st moved ty xs = some all)
    (count : ∀ {f st code u a}, visit f st code = some (u,a) → a.draws ≤ a.ticks) :
    (largest all).draws ≤ (largest all).ticks := by
  induction xs generalizing all with
  | nil => cases checked;exact Nat.le_refl _
  | cons h xs ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists] at checked
    obtain ⟨_,_,_,_,ran,_,rest,rfl⟩ := checked
    have := count ran
    have := ih rest
    simp only [largest]
    omega

#print axioms armAt
#print axioms upper
#print axioms counted

end Makoto.S1.HostReserve.StaticBox.Fork
