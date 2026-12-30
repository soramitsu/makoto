import HostMixedShutdownBudgetReplay

/-! Calls spend a fresh stack frame and reserve the cost of the
    entire callee. A return or a break may discard unused credit. -/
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

theorem action (fit : Fits p c.live.fid op n d)
    (active : Stack p c.live.fid d c.live.stack t.here work)
    (prev : Saved p d c.saved t.callers carry)
    (enough : c.ticks+n+work+carry ≤ b.steps) (room : c.saved.length+d < b.depth) :
    Keeps p b (t.change c.live.fid op) (act source b c op) := by
  cases fit with
  | next | switch =>
    refine ⟨⟨by simp [act],by simp [act]⟩,fun _ => ?_⟩
    exact ⟨_,_,_,active,prev,by change c.ticks + work + carry ≤ _; omega,room⟩
  | stop x y => exact failure x y
  | enter body le =>
    apply movingPaid (.block body active) prev _ room
    omega
  | @loop _ _ h w k l bound head body =>
    simp only [act,Tokens.change,bound,Option.getD_some]
    apply movingPaid (t := ⟨k::t.here,t.callers⟩) (.loop head body active) prev _ room
    change c.ticks + (cost k h w + work) + carry ≤ _
    omega
  | jump =>
    have after := active.pop
    simp only [act]
    split at after <;> rename_i e <;> rw [e]
    · obtain ⟨_,stack,le⟩ := after
      apply movingPaid (t := ⟨t.here.tail,t.callers⟩) stack prev _ room
      omega
    simp [Keeps,Clear,continuing,after.1,after.2]
  | @call _ e z j locked fold body code _ =>
    have no : ¬ c.saved.length + 1 ≥ b.depth := by omega
    simp only [act,no,ite_false]
    refine ⟨⟨by simp,by simp⟩,fun _ =>
      ⟨e,z+0,work+carry,.block code .empty,.push active prev,?_,?_⟩⟩
    · have lt : z ≤ callCost locked z := callRoom
      dsimp only
      omega
    simp only [List.length_cons]
    omega
  | ret =>
    obtain ⟨used,calls⟩ := t
    dsimp only at prev
    cases c with
    | mk frame frames ticks =>
      cases frames with
      | nil => simp [act,Keeps,Clear,continuing]
      | cons saved rest =>
        cases prev with
        | @push _ _ ns more n m _ first remaining =>
          simp only [act,Tokens.change,List.headD_cons,List.tail_cons]
          refine ⟨?_,fun _ => ⟨_,_,_,first,remaining,?_,?_⟩⟩
          · simp [Clear]
            split <;> simp
          · dsimp only at enough ⊢
            omega
          simp only [List.length_cons] at room ⊢
          omega

#print axioms action
end Makoto.S1.Raw.EchoBudget
