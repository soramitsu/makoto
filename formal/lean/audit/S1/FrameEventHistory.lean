import FrameEventPass

/-! Arbitrary finite executions retain the result and exact statement
    count. The Rust correspondence needed on accepting generated calls
    can be stated using vector order and individual frame-loop passes. -/

namespace NativeProof.Frames.Storage.Memory.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

def run (p : Program) : Nat → Machine → Option Machine
  | 0,x => some x
  | iters+1,x => (Storage.next p x).bind (run p iters)

inductive Path (eval : Evaluator) (p : Program) : Nat → World → World → Prop where
  | stop {x} : Path eval p 0 x x
  | step {x y z n} (edge : Pass eval p x y) (tail : Path eval p n y z) : Path eval p (n+1) x z

variable {p : Program} {f : TypedFn} {x y : World} {iters : Nat}
    {m : Machine} {calls : Calls} {v : Value} {n : Nat} {finals : Locals}

theorem passes :
    run p iters (flip x).read = some m ↔
    ∃ y, Path evaluate p iters x y ∧ (flip y).read = m := by
  induction iters generalizing x with
  | zero =>
    constructor
    · intro ok
      exact ⟨x,.stop,Option.some.inj ok⟩
    · rintro ⟨y,done,eq⟩
      cases done
      exact congrArg some eq
  | succ iters ih =>
    rw [run,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,next,later⟩
      obtain ⟨mid,edge,rfl⟩ := transition.mp next
      obtain ⟨last,path,same⟩ := ih.mp later
      exact ⟨last,.step edge path,same⟩
    · rintro ⟨last,path,same⟩
      cases path with
      | step edge rest =>
        exact ⟨_,transition.mpr ⟨_,edge,rfl⟩,ih.mpr ⟨last,rest,same⟩⟩

theorem returns :
    run p iters (flip x).read = some (.returned n v finals) ↔
    ∃ h s, Path evaluate p iters x ⟨h,.returned n v s⟩ ∧ cells h s = finals := by
  rw [passes]
  constructor
  · rintro ⟨⟨h,st⟩,path,same⟩
    cases st with
    | active => cases same
    | returned =>
      cases same
      exact ⟨_,_,path,rfl⟩
  · rintro ⟨h,s,path,rfl⟩
    exact ⟨_,path,rfl⟩

theorem histories :
    Terminates (Storage.driver p f) (flip x).read ↔
    ∃ iters n h s, Path evaluate p iters x ⟨h,.returned n (.flag true) s⟩ := by
  constructor
  · intro done
    generalize eq : (flip x).read = m at done
    induction done generalizing x with
    | endAt yes =>
      obtain ⟨_,_,rfl⟩ := yes
      obtain ⟨h,s,path,_⟩ := (returns (iters := 0)).mp (congrArg some eq)
      exact ⟨_,_,h,s,path⟩
    | next edge _ ih =>
      rcases edge with rfl | ran
      · exact ih eq
      rw [← eq] at ran
      obtain ⟨mid,one,same⟩ := transition.mp ran
      obtain ⟨iters,n,h,s,more⟩ := ih same
      exact ⟨iters+1,n,h,s,.step one more⟩
  · rintro ⟨iters,n,h,s,path⟩
    generalize eq : (World.mk h (.returned n (.flag true) s)) = y at path
    induction path with
    | stop => rw [← eq]; exact .endAt ⟨_,_,rfl⟩
    | step edge _ ih => exact .next (Or.inr (Memory.advance (forward edge))) (ih eq)

theorem entry (h : Heap) (f : TypedFn) (args : List Value) :
    (flip (initial h f args)).read = start f args := by
  have same : flip (initial h f args) = initial h f args := by
    simp [flip,initial,state,stack,flipFrame,enter]
  rw [same,initialRead]

def covered (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  ∀ c w n, Admission.Generated c w n → calls c w n (.ok (.returned (.bool true))) →
    ∃ init iters ticks h s, Path evaluate p iters (initial init f (params c w n))
      ⟨h,.returned ticks (.flag true) s⟩

theorem equivalent : covered p f calls ↔ Storage.covered p f calls := by
  constructor
  · intro seen c w n yes
    obtain ⟨init,_,_,_,_,path⟩ := seen _ _ _ yes.1 yes.2
    exact ⟨_,entry init f _,histories.mpr ⟨_,_,_,_,path⟩⟩
  · intro seen c w n made yes
    obtain ⟨_,init,done⟩ := seen _ _ _ ⟨made,yes⟩
    let h : Heap := ⟨fun _ => .flag false,fun _ => .flag false⟩
    change _ = start f (params c w n) at init
    rw [init,← entry h] at done
    exact ⟨h,histories.mp done⟩

theorem indexed : covered p f calls ↔ Cursor.agrees p f calls :=
  equivalent.trans Storage.equivalence

run_cmd do
  checkNativeProofAxioms ``passes
  checkNativeProofAxioms ``returns
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``indexed

end NativeProof.Frames.Storage.Memory.Events
