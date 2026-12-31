import HostHeapConsumeEngine

/-! A continuation follows the actual answer and history. A regular
    Core step charges one tick, while an arm pop charges only fuel.
    The remaining fuel also gives a lower bound on unissued names. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev pc := StaticBox.Across.point
abbrev Post := List Scope → Scope → Prop

def Run (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (c : Config Window) (s : Scope) (ticks frames : Nat) (post : Post) :=
  ∀ (b : Budget) (fuel : Nat), 2 ≤ b.depth → c.ticks ≤ b.steps → fuel ≤ s.mem.data.stock.length →
    match drive machine (engine a o) p f b fuel c s with
    | .rejected why .. => why = .limit ∧ (b.steps < ticks ∨ fuel < frames)
    | .success out =>
      Full.Correct machine (engine a o) p f b c s out ∧
      out.value = Full.unit ∧ out.state.ticks = ticks ∧ out.history.length = frames ∧
      (∀ t ∈ out.history, Good t.mem) ∧ post out.history out.memory

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t : Scope} {c d : Config Window} {advice : Advice} {mark : Mark}
    {ticks frames : Nat} {post next : Post}

theorem precede (reply : effectAt machine (engine a o) p f s c.live.stack =
      .ok {data := t,advice := advice})
    (choice : advice ∈ Full.policy.choices (erase machine c))
    (typed : Full.valid (engine a o) p f s t) (safe : Good t.mem) (room : d.ticks ≤ ticks)
    (stock : s.mem.data.stock.length ≤ t.mem.data.stock.length+1)
    (cost : ∀ b, c.ticks ≤ b.steps → spent machine b c = decide (b.steps < d.ticks))
    (jump : ∀ b, 2 ≤ b.depth → d.ticks ≤ b.steps → step machine p b advice c = ⟨mark,.running,d⟩)
    (extend : ∀ xs last, next xs last → post (t::xs) last)
    (after : Run p f a o d t ticks frames next) :
    Run p f a o c s ticks (frames+1) post := by
  intro b fuel depth time names
  cases fuel with
  | zero => exact ⟨rfl,.inr (Nat.succ_pos _)⟩
  | succ k =>
    rw [drive,cost b time]
    by_cases enough : b.steps < d.ticks
    · rw [if_pos (decide_eq_true enough)]
      exact ⟨rfl,.inl (Nat.lt_of_lt_of_le enough room)⟩
    rw [if_neg (by simp [enough])]
    have more := Nat.le_of_not_gt enough
    have event := jump b depth more
    simp only [reply,event,typed.1,if_true]
    have rest := after b k depth more (by omega)
    cases ran : drive machine (engine a o) p f b k d t with
    | rejected why site count =>
      rw [ran] at rest
      exact ⟨rest.1,rest.2.imp_right Nat.succ_lt_succ⟩
    | success out =>
      rw [ran] at rest
      obtain ⟨⟨allowed,control,size,final,cuts,cut,all⟩,value,timing,length,good,endState⟩ := rest
      refine ⟨⟨⟨choice,?_⟩,?_,congrArg Nat.succ size,Full.ended typed final,t::cuts,?_,?_⟩,
        value,timing,congrArg Nat.succ length,?_,extend _ _ endState⟩
      · simp only [event]
        exact fun _ => allowed
      · simp [run,event,continuing,control]
      · exact congrArg (t :: ·) cut
      · intro u member
        rcases List.mem_cons.mp member with rfl|member
        · exact typed
        · exact Full.composed typed (all u member)
      · intro u member
        rcases List.mem_cons.mp member with rfl|member
        · exact safe
        · exact good u member

theorem validStep {r v : State} (kept : SharedHeap.Kept r v)
    (slots : v.data.store.locals = (blank f).locals)
    (paid : r.data.store.retired <:+ v.data.store.retired) :
    Full.valid (engine a o) p f (home r) (home v) := by
  unfold Full.valid
  rw [books,books]
  exact ⟨Alias.blankTyped (s := v) slots,kept.2,kept.1.owners,paid⟩

#print axioms precede
#print axioms validStep
end Makoto.S1.HostReserve.Shared.Consume
