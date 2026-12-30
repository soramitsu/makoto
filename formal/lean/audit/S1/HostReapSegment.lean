import HostReapSweep

/-! A cooperative tick consists of the original operation and reclamation
    of any newly absent results. Each operation takes two selectors. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V] {i j k : Nat}

def Segment (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x z : System C V) (a : Answer V) (t u : Table C V) (k : Nat) :=
  ∃ q w, x.stack x.pool.current.id = some q ∧
    let mid := told t x.pool.current.id q (execute (request x.pool a))
    Tasks.Step (machine cur p b) (.running t) (.running mid) ∧
    Tasks.Step (machine cur p b) (.running mid) (.running w) ∧
    Accurate z w ∧ Sized w ∧ Sweep z w k u ∧ k ≤ z.pool.next

theorem segment (same : Accurate x t) (sizes : Sized t) (good : Closed p)
    (ok : Ready cur p x) (active : x.pool.stop = .live)
    (live : (tick cur p b c x a).pool.stop = .live) :
    let z := tick cur p b c x a
    ∃ k u, Segment cur p b x z a t u k ∧ Exact z u := by
  obtain ⟨q,seen,checked⟩ := ok.2.2.1
  let z := tick cur p b c x a
  let m : Model C V := machine cur p b
  let r := execute (request x.pool a)
  have visibleSlot := visible same.1 seen
  have live' : (commit cur p c x a (command cur p q) (event cur p b x.pool a q)).pool.stop =
      .live := by simpa only [tick,active,seen,event] using live
  have target := (advancing (b := b) (a := a.localStep) good checked).2
  obtain ⟨w,move,matchEnd⟩ := action (y := q) m same.1 r (head.mp ok.1).2.2.2.1 target live'
  have matched : Accurate z w := by
    simp only [z,tick,active,seen]
    exact after same ok.1 move matchEnd
  have fit := stepSized (informed sizes visibleSlot) (engaged _ _ _) move
  have next := tickBacked ok.1 (tracking (b := b) (c := c) good ok.2.1 a).1 live
  obtain ⟨k,u,bound,swept,tidy⟩ := sweep next fit matched
  exact ⟨k,u,⟨q,w,seen,signal visibleSlot r,Tasks.Step.schedule (engaged _ _ _) move,
    matched,fit,swept,bound⟩,tidy⟩

theorem appendSteps {m : Model C V} {w : Table C V}
    (start : Steps m i t u) (finish : Steps m j u w) : Steps m (i+j) t w := by
  induction start with
  | done => simpa using finish
  | step move _ ih =>
    rw [Nat.succ_add]
    exact .step move (ih finish)

theorem steps {z : System C V} (ok : Backed z) (trace : Segment cur p b x z a t u k) :
    Steps (machine cur p b) (2*(1+k)) t u := by
  obtain ⟨_,_,_,first,second,more,_,clean,_⟩ := trace
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
  exact .step first (.step second (replaySweep ok more clean))

#print axioms segment
#print axioms appendSteps
#print axioms steps
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
