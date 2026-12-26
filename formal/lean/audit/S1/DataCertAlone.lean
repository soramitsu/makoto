import DataCertRun
import DataGoalAlone
import DataGoalLevel
import DataGoalRule

/-! Certificates for one function of a program whose other functions may call,
    borrow, slice or use vectors. The premises about the function that runs are
    results of functions. -/
namespace Makoto.S1.Raw.Full.Goal.Cert
open Schema NativeProof
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {k : DirectAffineGoal.Kernel} {p : Program} {f : Func} {fid : Nat} {args : List Value} {b : Budget} {n : Nat}
  {gs : List Obligation} {bytes : List UInt8} {code : Block} {cs : List Certificate}

/-- Each run on the machine with calls, loans, slices and vectors returns with
    the postconditions of the function or exhausts its budget. -/
theorem certificatesCalls (read : decode bytes = some p) (fine : Static.function p f = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (covered : coversAll k cs gs = true) (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value) ∨
      ∃ i ticks, Calls.entry bytes fid args b n = .rejected .limit i ticks :=
  fromBytesCalls read fine index body made (fun g inside _ => (settledAll covered g inside).valid) good pre

/-- Without permission to diverge, each run with enough steps returns. -/
theorem certificatesCallsTotal (read : decode bytes = some p) (fine : Static.function p f = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (covered : coversAll k cs gs = true) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value :=
  totalCalls read fine index body made (fun g inside => (settledAll covered g inside).valid) finite good pre

/-! Programs whose functions call each other with values and loans. -/

/-- Each function with a body has accepted certificates for its obligations. -/
def Covered (k : DirectAffineGoal.Kernel) (p : Program) (cs : Nat → List Certificate) : Prop :=
  ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true → ∃ gs, goals p f = some gs ∧ coversAll k (cs i) gs = true

theorem settledBy {cs : Nat → List Certificate} (all : Covered k p cs) : Goal.Settled p := fun i f found body =>
  have ⟨gs,made,ok⟩ := all i f found body
  ⟨gs,made,fun o inside => (settledAll ok o inside).valid⟩

/-- Each run of any function returns with its postconditions or exhausts its
    budget, also through its calls. -/
theorem certificatesStack {rule : Calls.Rule} {cs : Nat → List Certificate} (read : decode bytes = some p)
    (law : Lawful rule) (accepted : Calls.accepts rule p = true) (all : Covered k p cs) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p fid args b n out) ∨
      ∃ i ticks, Calls.entry bytes fid args b n = .rejected .limit i ticks :=
  fromBytesStack read law accepted (fun i f found body => have ⟨gs,made,valid⟩ := settledBy all i f found body
    ⟨gs,made,fun o inside _ => valid o inside⟩) index body good pre

/-- A function that may not diverge returns with enough depth and steps, if
    calls form no cycle except direct recursion. -/
theorem certificatesStackTotal {rule : Calls.Rule} {cs : Nat → List Certificate} (read : decode bytes = some p)
    (law : Lawful rule) (accepted : Calls.accepts rule p = true) (all : Covered k p cs) (levels : layered p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, Calls.entry bytes fid args b n = .success out ∧ Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p fid args b n out :=
  totalBytesStack read law accepted (settledBy all) (layeredSound levels) index body finite good pre

#print axioms certificatesStack
#print axioms certificatesStackTotal
#print axioms certificatesCalls
#print axioms certificatesCallsTotal
end Makoto.S1.Raw.Full.Goal.Cert
