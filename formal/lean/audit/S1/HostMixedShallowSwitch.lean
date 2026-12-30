import HostMixedCounterConfigured

/-! Trimming the frame allowance leaves the option switch unchanged.
    Its selected path never calls another function. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}

variable {k : Tasks.Kind} {value : Option Raw.Full.Value}
    {body : Raw.Block} {pc n depth : Nat}

theorem switch (ran : unwrap p b a k = some (v,value)) :
    unwrap p b (lowerNode a) k = some (lowerNode v,value) := by
  have move : ∀ x, unwrapPath p b (lowerNode a) k x = unwrapPath p b a k x := by
    intro x
    rfl
  have stored : store (lowerNode a) = store a := rfl
  have holes : ∀ i, hole (lowerNode a) i = hole a i := fun _ => rfl
  have frame : (lowerNode a).aux = a.aux := rfl
  simp only [unwrap,move,stored,holes,frame,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def] at ran ⊢
  obtain ⟨w,guard,t,read,done⟩ := ran
  refine ⟨w,guard,t,read,?_⟩
  split at done <;> rename_i bit <;> first | rw [if_pos bit] | rw [if_neg bit]
  all_goals cases k <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done ⊢
  all_goals
    repeat' first
      | exact ⟨congrArg lowerNode done.1,done.2⟩
      | obtain ⟨witness,hit,done⟩ := done
        refine ⟨witness,hit,?_⟩

theorem selected (fit : OptionStep.Loaded p a) (ctrl : a.ctrl = OptionStep.frame body pc n)
    (test : OptionStep.scan k body pc = true) (active : OptionStep.Present a k)
    (wide : 3 ≤ slice) (ran : unwrap p ⟨n+3,depth⟩ a k = some (v,value))
    (endAt : v.ctrl.ticks ≤ n+3) (b : Raw.Budget) (o : Heap.Oracle)
    (service : HostBox.Request emptyObs) (minimum level : Nat) (worker : Raw.Budget) :
    let d := serving p service level minimum slice worker mode
    (machine p b o d).dispatch (lowerNode a) = Clock.finish (lowerNode v,value) := by
  have lowered : OptionStep.Loaded p (lowerNode a) :=
    ⟨fit.source,fit.fid,fit.clear,fit.shape⟩
  have slots : OptionStep.Present (lowerNode a) k := by
    cases k <;> exact active
  exact OptionStep.scheduled (mode := mode) lowered ctrl test slots wide (switch ran) endAt
    b o service minimum level worker

#print axioms switch
#print axioms selected
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
