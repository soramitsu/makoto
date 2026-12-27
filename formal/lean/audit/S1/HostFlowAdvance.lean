import HostFlowStatement

/-! Preservation at the next driver step, including the end of a block
    and each transition between the loop head and body. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {allows : Nat → Bool} {root : Origin} {p : Schema.Program} {f : Func} {m : Calls.State} {c : Raw.Config Window}
  {b : Raw.Budget} {obs : Machine.Obs}

theorem advance (selected : ClosedCalls p allows)
    (inv : Inv allows root p b c m) (room : spent machine b c = false)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack)
      (Ends allows root p b c) := by
  obtain ⟨g,inv⟩ := inv
  have good := inv.good
  obtain ⟨st,live,ok⟩ := inv.checked
  match top : c.live.stack with
  | [] => rw [top] at ok; exact ok.elim
  | .block x::k =>
    rw [top] at ok
    have view := machine.current x
    simp only [effectAt]
    cases found : machine.fetch x with
    | none =>
      rw [found] at view
      have empty : machine.rest x = [] := by cases h : machine.rest x <;> simp_all [uncons]
      obtain ⟨o,code,fine⟩ := ok
      rw [empty] at code
      simp only [block,Option.some.injEq] at code
      subst o
      refine continues inv (out := m.live.store) (k := k) (n := c.ticks)
        (waited := c.live.waited) ?_ live (fun _ _ _ _ => .refl) (fine.1 st rfl)
      simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,moving,Config.set]
      trivial
    | some pair =>
      obtain ⟨s,next⟩ := pair
      rw [found] at view
      have code : machine.rest x = s :: machine.rest next := by
        cases h : machine.rest x <;> simp_all [uncons]
      have flow : Flows p g allows (s :: machine.rest next) st (dest p g allows k) := by rw [← code]; exact ok
      obtain ⟨o,pass,fine⟩ := splitBlock flow
      have left : c.ticks < b.steps := by
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at room
        omega
      exact statement selected inv live top found left pass fine w rs
  | .loop l q first::k =>
    rw [top] at ok
    cases q with
    | top =>
      have left : ¬ c.ticks + 1 > b.steps := by
        simp only [spent,top,decide_eq_false_iff_not] at room
        omega
      obtain ⟨e,sub,again⟩ := ok
      refine continues inv (out := m.live.store)
        (k := .block (machine.start l.head)::.loop l .head false::k)
        (n := c.ticks+1) (waited := c.live.waited) ?_ live (fun _ _ _ _ => .refl) ⟨e,sub,?_⟩
      · simp only [Raw.step,top,Raw.dispatch,phaseStep,left,if_false,moving,Config.set]
        trivial
      · show Flows p g allows (machine.rest (machine.start l.head)) e _
        rw [machine.init]
        exact looped again
    | head =>
      obtain ⟨u,read,leave,body⟩ := ok
      obtain ⟨out,adv,ran,pass,fixed,post⟩ := guardStep (functionParts good).2.1 live read w rs
      rw [effectAt,ran]
      cases choose : adv.condition with
      | true =>
        refine continues inv (k := .block (machine.start l.body)::.loop l .body false::k)
          (n := c.ticks) (waited := c.live.waited) ?_ post fixed (.self ?_)
        · simp only [Raw.step,top,Raw.dispatch,phaseStep,pass,choose,Bool.false_eq_true,if_false,if_true,moving,Config.set]
          trivial
        · show Flows p g allows (machine.rest (machine.start l.body)) u _
          rw [machine.init]
          exact body
      | false =>
        refine continues inv (k := k) (n := c.ticks) (waited := c.live.waited) ?_ post fixed leave
        simp only [Raw.step,top,Raw.dispatch,phaseStep,pass,choose,Bool.false_eq_true,if_false,moving,Config.set]
        trivial
    | body =>
      refine continues inv (out := m.live.store) (k := .loop l .top false::k) (n := c.ticks)
        (waited := c.live.waited) ?_ live (fun _ _ _ _ => .refl) (.self ok)
      simp only [Raw.step,top,Raw.dispatch,phaseStep,moving,Config.set]
      trivial

#print axioms advance
end Makoto.S1.HostLive.StaticFlow
