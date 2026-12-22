import LoanRecognizeBytes

/-! The helper can keep its predecessor contract and lose its borrower
call. The scalar test still passes. The service comparison must fail. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {p : Schema.Program}

theorem disconnected (missing : ¬ Interface p) : recognize p = none := by
  cases ok : recognize p with
  | none => rfl
  | some s => exact (missing (sound ok).2.1).elim

theorem changed_entry (h : p.entry ≠ some 11) : recognize p = none := by
  apply disconnected
  intro connected
  have denied : graph p = none := by simp [graph,h,guard]
  rw [connected.1] at denied
  contradiction

theorem altered_step (h : Contracts.specification p 10 ≠ some Contracts.helper) :
    recognize p = none := by
  cases ok : recognize p with
  | none => rfl
  | some s => exact (h (sound ok).2.2.2.1.step).elim

theorem altered_count
    (h : Infer.promises p ≠ some ([],[Contracts.countClaim])) : recognize p = none := by
  cases ok : recognize p with
  | none => rfl
  | some s => exact (h (sound ok).2.2.2.1.count).elim

def edit (p : Schema.Program) (i : Nat) (change : Schema.Func → Schema.Func) :=
  {p with fns := p.fns.modify i change}

def noCall (p : Schema.Program) :=
  edit p 10 (fun g => {g with body := g.body.map List.tail})

def movedSite (p : Schema.Program) :=
  edit p 7 (fun g =>
    {g with body := g.body.map (fun code => code.modify 0 (fun s => {s with site := 99}))})

theorem refuses_service :
    Infer.accepts (noCall Release.actual) Release.fragment 16 3 = true ∧
    signatures (noCall Release.actual) 3 = true ∧
    graph (noCall Release.actual) = some (Sequence.Demo.series 1) ∧
    services (noCall Release.actual) = none ∧
    recognize (noCall Release.actual) = none := by
  have missing : services (noCall Release.actual) = none := by core_refl
  refine ⟨by core_refl,by core_refl,by core_refl,missing,disconnected ?_⟩
  intro link
  rw [link.2] at missing
  contradiction

theorem refuses_graph :
    Infer.accepts (movedSite Release.actual) Release.fragment 16 3 = true ∧
    signatures (movedSite Release.actual) 3 = true ∧
    services (movedSite Release.actual) = some (loopCall,dispatch,dispatch) ∧
    (graph (movedSite Release.actual)).isSome = true ∧
    recognize (movedSite Release.actual) = none := by
  have mismatch : connected (movedSite Release.actual) = false := by core_refl
  refine ⟨by core_refl,by core_refl,by core_refl,by core_refl,disconnected ?_⟩
  intro link
  rw [(connected_iff _).mpr link] at mismatch
  contradiction

#print axioms changed_entry
#print axioms refuses_service
#print axioms refuses_graph
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
