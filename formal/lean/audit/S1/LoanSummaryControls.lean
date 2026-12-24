import LoanSummaryRelease

/-! Falsification does not execute a child body. The weak-contract
counterexample uses an identity reply that satisfies all typing, loan
and restoration duties but violates the caller's required value. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary.Controls
open Sequence Sequence.Demo Example Fixture Lengths Lengths.Merged Lengths.Use
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def zeros : Row := ⟨0,0,0,0,0,0,0⟩
def args := outerInput zeros zeros zeros zeros
def startState := Use.selected zeros zeros zeros zeros
def parent := header (dispatcher 0)
def changedCell : Option Value → Int
  | some (.array [_,.record _ [.record _ [.array (_::_::.scalar (.num _ n)::_),_],_]]) => n
  | _ => -1

theorem changed (result : args 0 = some (.array [payload zeros zeros,answer 1 zeros zeros zeros])) :
    False := by
  have impossible : (0 : Int) = 8 := congrArg changedCell result
  omega

/-- The real procedure changes a specific zero to eight, so requiring
an unchanged parent value is too strong. -/
def unchanged : Spec := fun _ _ s t => t 0 = s 0

theorem falseOutput : ¬ Closed unchanged good (oracle batch) := by
  apply refuse allSites (i := 8) (f := parent) rfl (initiated 1 zeros zeros zeros zeros)
  intro t final same
  have answer := combined.guarantees.contracts 8 parent rfl args
    (initiated 1 zeros zeros zeros zeros) t final
  exact changed (Eq.trans (Eq.symm same) answer)

/-- A false child postcondition cannot pass simply by making every
continuation implication vacuous. -/
def emptyChild : Spec := fun i f s t => if i = 6 then False else effects 1 i f s t

theorem noReply : ¬ Closed emptyChild good (oracle batch) := by
  have ok : Starts good.toWorld (header (caller 2 2)) (input zeros zeros) := by
    have prior := Example.start true 2 2 zeros zeros
    exact ⟨prior.valid,prior.live,prior.vacant,prior.positive⟩
  apply refuse allSites (i := 6) (f := header (caller 2 2)) rfl ok
  intro t _ denied
  exact denied

def loose : Spec := fun i f s t => if i = 7 then True else effects 1 i f s t

theorem weakChild : ¬ Closed loose good (oracle batch) := by
  intro passed
  have start := initiated 1 zeros zeros zeros zeros
  have claim := passed 8 parent rfl args start
  change obligations loose good 8 parent (oracle batch 8) (loose 8 parent args)
    (.call (dispatcher 0).setup 2 transfer (.done [])) args at claim
  obtain ⟨saved,child,before,target,permitted,carry⟩ := claim
  have run : Calls.run good.types parent (oracle batch 8) (dispatcher 0).setup args =
      some startState := by rfl
  cases Option.some.inj (run.symm.trans before)
  cases target
  have checked : scan good.types parent.slots parent.formals (dispatcher 0).setup args =
      some startState := by rfl
  obtain ⟨_,typed,_⟩ := scanned start.valid checked 8
  obtain ⟨_,bindings,protect,_,entry⟩ := Sequence.prepared typed permitted
  let out := arguments transfer startState
  obtain ⟨restored,_,_,back⟩ := respond bindings typed protect entry.valid Keeps.refl.returns
  have result := carry out restored (by trivial) back
  obtain ⟨_,finish,post⟩ := result
  cases finish
  have seen := congrArg (fun r => r.bind (fun w => w 0)) back.completed.actions.restores
  have same : args 0 = restored 0 := seen
  exact changed (same.trans post)

def unranked := (series 1).env (fun _ => 0)

theorem noDescent : ¬ Closed (effects 1) unranked (oracle batch) := by
  intro passed
  have start : Starts unranked.toWorld parent args :=
    sameTable (d := good.toWorld) rfl (initiated 1 zeros zeros zeros zeros)
  have claim := passed 8 parent rfl args start
  obtain ⟨_,_,_,_,permitted,_⟩ := claim
  simp only [acceptsCall,Bool.and_eq_true,decide_eq_true_eq] at permitted
  have cycle : (0 : Nat) < 0 := permitted.1.1.1.1.1
  exact (Nat.lt_irrefl 0) cycle

theorem stalePosition : ¬ Check.Valid 0 batch := by
  intro accept
  have read := (Lengths.select accept.twelve).claim
  have changed : goal batch.g12.raw.claim ≠ some (⟨batch.g12.raw.root,layout12.names⟩,⟨0,true⟩) :=
    by decide +kernel
  exact changed read

end Makoto.S1.Loans.Nested.Borrow.Summary.Controls
