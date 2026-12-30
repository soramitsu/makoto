import HostMixedShutdownBudgetAction

/-! Show that actual control can always afford its next tick and
    stack frame. Neither early breaks nor suspended returns require
    charging any of the unused branch. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {t : Tokens}

theorem paidStep (paid : Paid p b t c) (allowed : Within t c a) :
    Keeps p b (t.after p c a) (step source p b a c) := by
  obtain ⟨⟨fid,stack,waited,unlock⟩,saved,ticks⟩ := c
  obtain ⟨ns,more⟩ := t
  obtain ⟨d,n,m,active,prev,enough,room⟩ := paid
  dsimp only at active prev enough room
  cases active with
  | empty => exact failure (why := .missingReturn) (by decide) (by decide)
  | @block xs ns code n work part rest =>
    cases part with
    | nil =>
      simp only [Tokens.after,step,dispatch,source,uncons,fetch]
      exact movingPaid rest prev (by dsimp only; omega) room
    | @cons i d stmt body n m head tail =>
      simp only [Tokens.after,step,dispatch,source,uncons,fetch]
      split
      · refine ⟨⟨by simp,by simp⟩,fun _ =>
          ⟨_,_,_,.block (.cons head tail) rest,prev,enough,room⟩⟩
      rw [if_neg (by omega)]
      exact action (head a) (.block tail rest) prev (by dsimp only;omega) room
  | @loop xs ns work k h z phase first l head body rest =>
    cases phase with
    | top =>
      rw [phaseTop] at enough
      simp only [Tokens.after,step,dispatch,source,phaseStep]
      rw [if_neg (by omega)]
      exact movingPaid (.block head (.loop head body rest)) prev (by dsimp only;omega) room
    | body =>
      simp only [Tokens.after,step,dispatch,phaseStep]
      exact movingPaid (.loop head body rest) prev enough room
    | head =>
      simp only [Tokens.after,step,dispatch,source,phaseStep]
      split
      · exact failure (why := .leaf) (by decide) (by decide)
      split
      · rename_i taken
        have pos := allowed taken
        cases k with
        | zero => exact False.elim (Nat.lt_irrefl 0 pos)
        | succ k =>
          rw [phaseHead] at enough
          simp only [Tokens.drop,taken,if_true,List.headD_cons,List.tail_cons,Nat.add_sub_cancel]
          exact movingPaid (.block body (.loop head body rest)) prev (by dsimp only;omega) room
      rename_i done
      simp only [Tokens.drop,done,List.tail_cons]
      exact movingPaid rest prev (by dsimp only;omega) room

#print axioms paidStep
end Makoto.S1.Raw.EchoBudget
