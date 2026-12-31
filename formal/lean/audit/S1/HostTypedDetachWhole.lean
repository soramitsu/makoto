import HostTypedDetachBudget

/-! A single scheduler budget covers the entire Echo launch. At any
    adequate depth both grant and denial finish this window exactly
    when 66 ticks are available. A smaller clock forces a step fault. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

variable {s : Mutex.Chain} {o : Heap.Oracle} {launch z child : Start}
    {stop final : Post.Config} {yes : Bool} {x : Context V} {v : V}

def stream (v : V) (yes : Bool) : List (Network.Answer V) :=
  let j := Post.selected yes
  launchAnswers v yes ++ afterAnswers v j (Post.before j) ++ afterAnswers v j (Post.later j)

variable [DecidableEq V]

theorem Run.whole (h : Run p launch z child stop final yes x codes v)
    (ticks : 66 ≤ b.steps) (depth : root.budget.depth ≤ b.depth) :
    Both p b codes (x.state child.ctrl .start launch.ctrl) (stream v yes)
      (x.state child.ctrl (released yes) final) := by
  obtain ⟨⟨spawn,_⟩,⟨convert,_⟩,_,⟨finish,_⟩⟩ := h
  have first : root.budget.steps ≤ b.steps := Nat.le_trans (by decide) ticks
  have a := runSame (codes := codes) (p := p) (cur := Raw.machine)
    (s := x.state child.ctrl .start launch.ctrl) (xs := launchAnswers v yes)
    first depth (by rw [spawn]; simp [Within,Context.state,Context.pool])
  have b1 := runSame (codes := codes) (p := p) (cur := Raw.machine)
    (s := x.state child.ctrl (result yes) z.ctrl)
    (xs := afterAnswers v (Post.selected yes) (Post.before (Post.selected yes)))
    first depth (by rw [convert]; simp [Within,Context.state,Context.pool])
  have c := runSame (codes := codes) (p := p) (cur := Raw.machine)
    (s := x.state child.ctrl (result yes) stop)
    (xs := afterAnswers v (Post.selected yes) (Post.later (Post.selected yes)))
    (b := Post.longer) (big := b) ticks depth
    (by rw [finish]; simp [Within,Context.state,Context.pool])
  apply both
  simp only [stream,run,List.foldl_append]
  rw [show List.foldl _ _ _ = _ from a.trans spawn]
  rw [show List.foldl _ _ _ = _ from b1.trans convert]
  exact c.trans finish

theorem Run.short (h : Run p launch z child stop final yes x codes v)
    (start : launch.ctrl.ticks = 57) (done : final.ticks = 66)
    (depth : root.budget.depth ≤ b.depth) (short : b.steps < 66) :
    let before := x.state child.ctrl .start launch.ctrl
    let xs := stream v yes
    (run Raw.machine p b codes before xs).pool.stop = .fault .steps ∧
    (run Raw.source p b codes (observe Raw.machine before) xs).pool.stop = .fault .steps := by
  let before := x.state child.ctrl .start launch.ctrl
  let xs := stream v yes
  have fault : (run Raw.machine p b codes before xs).pool.stop = .fault .steps := by
    by_cases bad : (run Raw.machine p b codes before xs).pool.stop = .fault .steps
    · exact bad
    let top := {b with steps := 66}
    have same : run Raw.machine p top codes before xs = run Raw.machine p b codes before xs :=
      runSame (Nat.le_of_lt short) (Nat.le_refl _) ⟨bad,fun _ => rfl⟩
    have exactRun := same.symm.trans (h.whole (b := top) (Nat.le_refl _) depth).1
    have live : (run Raw.machine p b codes before xs).pool.stop = .live := by
      rw [exactRun];rfl
    have room := liveBound live
    rw [exactRun] at room
    change final.ticks ≤ max launch.ctrl.ticks b.steps at room
    omega
  exact ⟨fault,by rw [← Network.execution];exact fault⟩

def Threshold (p : Schema.Program) (launch child : Start) (final : Post.Config)
    (yes : Bool) (x : Context V) (codes : Codes V) (v : V) : Prop :=
  ∀ b : Raw.Budget, root.budget.depth ≤ b.depth →
    let before := x.state child.ctrl .start launch.ctrl
    let xs := stream v yes
    if 66 ≤ b.steps then
      Both p b codes before xs (x.state child.ctrl (released yes) final)
    else
      (run Raw.machine p b codes before xs).pool.stop = .fault .steps ∧
      (run Raw.source p b codes (observe Raw.machine before) xs).pool.stop = .fault .steps

theorem Paired.threshold (h : Paired p o s launch z child yes stop final)
    (start : launch.ctrl.ticks = 57) (seed : Seed) (now : Nat) (log : List (Nat × Network.Reply Raw.Full.Value))
    (c : Codes Raw.Full.Value) (value : Raw.Full.Value) :
    Threshold p launch child final yes (registry s o launch seed now log) c value := by
  have run := h.2.2.2.2.2.2.1 seed now log c value
  intro b deep
  dsimp only
  split
  · rename_i room; exact run.whole room deep
  · rename_i short; exact run.short start h.1.path.endTicks deep (Nat.lt_of_not_ge short)

#print axioms Run.whole
#print axioms Run.short
#print axioms Paired.threshold
end Makoto.S1.Cooperative.Network.Typed.Detach
