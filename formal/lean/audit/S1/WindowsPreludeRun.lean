import WindowsPreludeRunRead

/-! The initial answers are consumed by task 1 in order before the
    allocation draw. Both checked cursors then agree on the suffix
    schedule, deliveries, ticks and typed answers for the chosen arm. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Final Denial)

def observed (k : Nat) (early : Tape) (r : JoinResults) (no : Denial) (z : Final) : Bool :=
  decide (z.bits ≠ [] ∧ z.order.take early.length = List.replicate early.length 1) &&
    Pauses.observed k r no {z with order := z.order.drop early.length}

def Order (k : Nat) (early : Tape) (g : Bool) (r : JoinResults) (no : Denial) (ids : List Nat) :=
  ∃ suffix, ids = List.replicate early.length 1 ++ suffix ∧ Pauses.Order k g r no suffix

def Runs (k : Nat) (early : Tape) (p : Schema.Program) (entry : Nat) (b : Raw.Budget)
    (c : Codes Raw.Full.Value) (fuel : Nat) (r : JoinResults) (no : Denial) :=
  ∀ seed (alloc : Nat → Bool) n, ∃ z xs rest,
    let g := alloc n
    Draws.play Raw.machine p b c fuel (script k early r no) (initial Raw.machine p entry seed)
      alloc n = some z ∧
    Draws.play Raw.source p b c fuel (script k early r no) (initial Raw.source p entry seed)
      alloc n = some (Draws.sourceLeaf Raw.machine z) ∧
    z.bits = [g] ∧ z.order.length ≤ fuel ∧ Order k early g r no z.order ∧
    Explore.CheckedRun Raw.machine p b c entry seed z.order xs z.state ∧
    Explore.CheckedRun Raw.source p b c entry seed z.order xs (observe Raw.machine z.state) ∧
    Explore.Reads (typedTape k early r no g) z.order xs rest ∧
    Explore.stream z.order xs 1 = early ++
      (if g then Pauses.parentTape k r else Declined.replies false [] no.out) ∧
    Explore.stream z.order xs 2 = (if g then workerTape r else []) ∧
    Pauses.FinalState k g r no z.state ∧ Pauses.FinalState k g r no (observe Raw.machine z.state)

variable {k : Nat} {early : Tape} {bs : List UInt8} {depth entry fuel : Nat} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes Raw.Full.Value} {r : JoinResults} {no : Denial} {zs : List Final}

theorem allRuns (scan : Registry.check bs depth entry = some p)
    (cover : Draws.Covers p entry b c fuel (script k early r no) zs)
    (ok : zs.all (observed k early r no)) : Runs k early p entry b c fuel r no := by
  intro seed alloc n
  obtain ⟨z,_,mem,ran,src,_,_,_,_,_,paid,_⟩ := cover seed alloc n
  have check := List.all_eq_true.mp ok _ mem
  change observed k early r no z = true at check
  obtain ⟨used,good⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨bits,xs,rest,ids,pre,left,path,read⟩ :=
    launchRead ran (fun _ => ⟨rfl,rfl⟩) (of_decide_eq_true used).1
  have drop : z.order.drop early.length = ids := by simp [pre]
  rw [drop] at good
  obtain ⟨done,order,one,two⟩ :=
    Pauses.observedExit (z := {z with order := ids}) good bits left
  have alt := path.source
  rw [Network.start] at alt
  refine ⟨z,xs,rest,ran,src,bits,paid,⟨ids,pre,order⟩,
    Explore.checkedRun scan path,
    Explore.checkedRun scan alt,read,?_,?_,done,Pauses.finalSource done⟩
  · have head := read.reconstruct.2 1
    rw [one,List.append_nil] at head
    rw [head]
    cases alloc n <;> rfl
  · cases h : alloc n with
    | true =>
      have tail := read.reconstruct.2 2
      rw [two h,List.append_nil,h] at tail
      exact tail
    | false =>
      change Pauses.Order k (alloc n) r no ids at order
      simp only [h,Pauses.Order,Bool.false_eq_true,↓reduceIte] at order
      rw [pre,order,List.replicate_append_replicate]
      exact Invocation.alone _ _

#print axioms allRuns
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
