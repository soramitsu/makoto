import WindowsPausesRunExit

/-! Tie the two typed paths to one executable scheduler, for all
    seeds and every initial position in the spawn allocation stream.
    The worker consumes nothing on refusal. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
open Invocation (Final Denial)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Runs (k : Nat) (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (c : Codes Raw.Full.Value)
    (fuel : Nat) (r : JoinResults) (no : Denial) :=
  ∀ seed (alloc : Nat → Bool) n, ∃ z xs rest,
    let g := alloc n
    Draws.play Raw.machine p b c fuel (script k r no) (initial Raw.machine p entry seed)
      alloc n = some z ∧
    Draws.play Raw.source p b c fuel (script k r no) (initial Raw.source p entry seed)
      alloc n = some (Draws.sourceLeaf Raw.machine z) ∧
    z.bits = [g] ∧ z.order.length ≤ fuel ∧ Order k g r no z.order ∧
    Explore.CheckedRun Raw.machine p b c entry seed z.order xs z.state ∧
    Explore.CheckedRun Raw.source p b c entry seed z.order xs (observe Raw.machine z.state) ∧
    Explore.Reads (typedTape k r no g) z.order xs rest ∧
    Explore.stream z.order xs 1 = (if g then parentTape k r else Declined.replies false [] no.out) ∧
    Explore.stream z.order xs 2 = (if g then workerTape r else []) ∧
    FinalState k g r no z.state ∧ FinalState k g r no (observe Raw.machine z.state)

variable {k : Nat} {bs : List UInt8} {depth entry fuel : Nat} {p : Schema.Program} {b : Raw.Budget}
    {c : Codes Raw.Full.Value} {r : JoinResults} {no : Denial} {zs : List Final}

theorem finalSource {g : Bool} {s : System Raw.Window Raw.Full.Value}
    (h : FinalState k g r no s) : FinalState k g r no (observe Raw.machine s) := by
  cases g <;> obtain ⟨stop,log,time,next,empty,root,child⟩ := h <;>
    exact ⟨stop,log,time,next,empty,by simp [observe,root],by simp [observe,child]⟩

theorem allRuns (scan : Registry.check bs depth entry = some p)
    (cover : Draws.Covers p entry b c fuel (script k r no) zs)
    (ok : zs.all (observed k r no)) : Runs k p entry b c fuel r no := by
  intro seed alloc n
  obtain ⟨z,_,mem,ran,src,_,_,_,_,_,paid,_⟩ := cover seed alloc n
  obtain ⟨bits,xs,rest,left,path,read⟩ := launchRead ran
  obtain ⟨done,order,one,two⟩ := observedExit (List.all_eq_true.mp ok _ mem) bits left
  have alt := path.source
  rw [Network.start] at alt
  refine ⟨z,xs,rest,ran,src,bits,paid,order,Explore.checkedRun scan path,
    Explore.checkedRun scan alt,read,?_,?_,done,finalSource done⟩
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
      simp only [h,Order,Bool.false_eq_true,↓reduceIte] at order
      rw [order]
      exact Invocation.alone _ _

#print axioms finalSource
#print axioms allRuns
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
