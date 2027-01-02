import WindowsScheduleRun
import WindowsScheduleStreams

/-! A concrete scheduler keeps its seed. Its steps and the answers
    taken from each tape determine a unique route through first return.
    The seed-free exploration may include additional orders. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false

variable {C V : Type} [DecidableEq V]

/-- Each step starts live and names the running task. The last
    observation is unrestricted, including a cut before the first step. -/
inductive Segment (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V) :
    System C V → List Nat → List (Answer V) → System C V → Prop where
  | nil (s) : Segment cur p b c s [] [] s
  | step {s ids a xs t} : s.pool.stop = .live →
      Segment cur p b c (tick cur p b c s a) ids xs t →
      Segment cur p b c s (s.pool.current.id::ids) (a::xs) t

variable {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget} {c : Codes V}
    {s t u : System C V} {xs ys : List (Answer V)} {ids js : List Nat}
    {data rest left : Tapes V}

theorem Route.segment (path : Route cur p b c s ids xs t) :
    Segment cur p b c s ids xs t := by
  induction path with
  | done => exact .nil _
  | step live _ ih => exact .step live ih

theorem routePrefix (path : Route cur p b c s ids xs t) (read : Reads data ids xs rest)
    (part : Segment cur p b c s js ys u) (other : Reads data js ys left) :
    run cur p b c s ys = u ∧ ys.length ≤ xs.length ∧
      ∃ ds zs, ids = js ++ ds ∧ xs = ys ++ zs ∧
        Route cur p b c u ds zs t ∧ Reads left ds zs rest := by
  induction part generalizing ids xs t data rest left with
  | nil =>
    cases other
    exact ⟨rfl,Nat.zero_le _,ids,xs,rfl,rfl,path,read⟩
  | step live _ ih =>
    cases path with
    | done returned => rw [live] at returned; contradiction
    | step _ tail =>
      cases read with
      | cons head after =>
        cases other with
        | cons first later =>
          cases Option.some.inj (head.symm.trans first)
          obtain ⟨state,bound,ds,zs,order,answers,route,tapes⟩ := ih tail after later
          exact ⟨state,Nat.succ_le_succ bound,ds,zs,congrArg (List.cons _) order,
            congrArg (List.cons _) answers,route,tapes⟩

theorem unique (path : Route cur p b c s ids xs t) (read : Reads data ids xs rest)
    (alt : Route cur p b c s js ys u) (other : Reads data js ys left) :
    ids = js ∧ xs = ys ∧ t = u ∧ rest = left := by
  obtain ⟨_,_,ds,zs,order,answers,route,tapes⟩ := routePrefix path read alt.segment other
  obtain ⟨v,returned⟩ := alt.finished.2.1
  cases route with
  | done =>
    cases tapes
    exact ⟨by simpa using order,by simpa using answers,rfl,rfl⟩
  | step live _ => rw [live] at returned; contradiction

#print axioms Route.segment
#print axioms routePrefix
#print axioms unique
end Makoto.S1.Cooperative.Network.Explore
