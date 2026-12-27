import HostFlowTiming

namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false

variable {allow : Policy} {p : Schema.Program} {cases : List SwitchArm} {arm : SwitchArm}
  {low high n : Nat} {site : Nat} {sp : Schema.Span} {xs : Block}
  {spine : Raw.Spine Window}

theorem order {v : Nat} {times : List Nat} (h : v ∈ times) :
    combine min times ≤ v ∧ v ≤ combine max times := by
  induction times with
  | nil => contradiction
  | cons x ys ih =>
    cases ys with
    | nil => simp [combine,List.mem_singleton.mp h]
    | cons y ys =>
      rw [combine,combine]
      rcases List.mem_cons.mp h with rfl | rest
      · omega
      · have := ih rest
        omega

theorem inCases {join : Nat → Nat → Nat} {d : Nat} (here : arm ∈ cases) :
    paths join arm.body d ∈ casePaths join cases d := by
  induction cases with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨_,_⟩ := a
    rw [casePaths,List.mem_cons]
    rcases List.mem_cons.mp here with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

theorem checkedCase (here : arm ∈ cases) (ok : chainCases p allow cases = true) :
    chain p allow arm.body = true := by
  induction cases with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨_,_⟩ := a
    rw [chainCases,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp here with rfl | h
    · exact ok.1
    · exact ih h ok.2

theorem caseTime {o : Schema.Operand} {next : Window}
    (rest : machine.rest next = xs) (here : arm ∈ cases)
    (bound : Timing low high n (⟨.Switch o cases,site,sp⟩::xs) spine) :
    Timing low high (n+1) arm.body (.block next :: spine) := by
  have least := (order (inCases (join := min) (d := paths min xs (pendingTicks min spine)) here)).1
  have most := (order (inCases (join := max) (d := paths max xs (pendingTicks max spine)) here)).2
  simp only [Timing,paths] at bound
  simp only [Timing,pendingTicks,rest]
  omega

end Makoto.S1.HostLive.StaticFlow.Sequence
