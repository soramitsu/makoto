import Generator

/- Exercises the quantifiers of the generator on unbounded programs.
The same body can be called at any index. -/
namespace Makoto.S1.Examples

def single (body : Code Nat Nat) (post : Nat → Nat → Nat → Prop)
    (total : Bool := true) : Program Nat Nat :=
  ⟨fun _ => ⟨body,fun _ => True,post,total⟩, measureOrder Prod.snd⟩

def recurse (prev : Nat → Nat) := single
  (.branch (fun n => decide (0 < n))
    (.seq (.call 0 prev (fun _ _ v => v + 1)) (.ret id))
    (.ret id))
  (fun n _ v => v = n)

theorem recursion : Forward.AllGoals (recurse Nat.pred) := by
  rw [Forward.exact]
  intro i n _
  simp [recurse,single,wp,thenPost,returns,measureOrder]
  intro pos
  exact ⟨show n-1 < n by omega, by omega⟩

theorem circular : ¬ Forward.AllGoals (recurse id) := by
  rw [Forward.exact]
  intro h
  have bad : 1 < (1 : Nat) := ((h 0 1 trivial).1 rfl).2.1 rfl |>.2
  omega

def tick : Code Nat Nat := .act (.checked fun n => .ok (n-1))

/-- A successful test takes the back edge.
A failed test must retain the state written by tick. -/
def countdown (body : Code Nat Nat) := single
  (.seq (.whileDo tick (fun n => decide (n ≠ 0))
    body
    (fun _ => True) (measureOrder id)) (.ret id))
  (fun _ t v => t = 0 ∧ v = 0)

theorem decreasing : Forward.AllGoals (countdown (.cont 0)) := by
  rw [Forward.exact]
  intro i n _
  simp [countdown,single,Code.whileDo,tick,wp,Op.checked,thenPost,
    loopPost,back,unwind,returns,measureOrder]
  intro u _
  show u - 1 < u
  omega

def nested (edge : Code Nat Nat) := single
  (.seq (.loop (fun _ => True) (measureOrder id)
    (.loop (fun _ => True) (measureOrder id) edge)) (.ret id))
  (fun _ _ _ => True)

/-- The inner exit targets the outer loop. -/
theorem break_two : Forward.AllGoals (nested (.brk 1)) := by
  rw [Forward.exact]
  simp [AllGoals,nested,single,wp,thenPost,loopPost,back,unwind,returns]

/-- A continue at depth one still needs the outer descent proof. -/
theorem continue_two : ¬ Forward.AllGoals (nested (.cont 1)) := by
  rw [Forward.exact]
  intro h
  have bad : 0 < (0 : Nat) := (((h 0 0 trivial).2 0 trivial).2 0 trivial).2 rfl
  omega

def forever : Code Nat Nat := .loop (fun _ => True) (measureOrder id) .skip

theorem may_diverge :
    Forward.AllGoals (single forever (fun _ _ _ => False) false) := by
  rw [Forward.exact]
  simp [AllGoals,single,forever,wp,loopPost,back]

theorem no_total :
    ¬ Forward.AllGoals (single forever (fun _ _ _ => False)) := by
  rw [Forward.exact]
  intro h
  have bad : 0 < (0 : Nat) := ((h 0 0 trivial).2 0 trivial).2 rfl
  omega

def hidden := single (.seq (.check (fun _ => False)) forever) (fun _ _ _ => True) false

theorem prefix_observed : ¬ Correct hidden := by
  intro ok
  have cut : Run hidden (hidden.lookup 0).body 0 0 .cut (False ∧ True) :=
    .seq .check .cut
  exact (ok.safe 0 0 trivial 0 _ _ cut).1.1

theorem prefix_rejected : ¬ Forward.AllGoals hidden :=
  fun ok => prefix_observed (Forward.sound ok)

/-- First match wins. An unreachable suffix contributes guarded goals. -/
theorem switch_first :
    Forward.AllGoals (single
      (.seq (.switch ⟨0,0,"unreachable",1⟩
         [(fun _ => true,.ret id),(fun _ => true,.abort ⟨0,1,"bad",1⟩)])
        (.check (fun _ => False))) (fun n _ v => v = n)) := by
  rw [Forward.exact]
  simp [AllGoals,single,Code.switch,wp,thenPost,returns]

end Makoto.S1.Examples
