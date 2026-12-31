import HostProjectedFieldsObserver

/-! Use the refined precondition when a checked outward
    coercion is present. Return both the source-level refinement and
    the exact projected arithmetic on the observed return store. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {selected : List Nat}
open Goal.WindowsMeaning

open Cooperative.Network
variable {obs : HostLive.Machine.Obs} {a : HostBox.Request obs} {code : Raw.Block}
    [m : Goal.Meaning]

def Answered (bytes : List UInt8) (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :=
  ∃ ans, HostReserve.enter p a = .success ans ∧ HostReserve.entry bytes a = .success ans ∧
    Typed.MixedReplay p a ans ∧
    Ensure.State p f a.args ans.memory.host.calls.live.store ans.value ∧
    Goal.Promises p f a.args ans.memory.host.calls.live.store ans.value ∧
    Refinements.Postcondition m p f a.args ans.memory.host.calls.live.store ans.value ∧
    Proper p (Ensure.view f a.args ans.memory.host.calls.live.store ans.value) f.ensures

theorem delivered {ids : List Nat} (viewed : clauses p f = true)
    (typed : Refinements.body p ids a.fid f = true)
    (ret : Ensure.supported f.ret = true) (sizes : LoanLengths.scan p = true)
    (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args)
    (ok : Typed.Mixed.Completed (@Typed.MixedReplay) bytes p a f) :
    Answered bytes p f a := by
  obtain ⟨ans,_,run,entry,replay,_,post⟩ := ok
  have state := Ensure.state ret sizes idx body good run
  have actual := Refinements.checkedPost typed idx good run post
  exact ⟨ans,run,entry,replay,state,post,actual,atReturn viewed good state actual⟩

#print axioms delivered
end Makoto.S1.HostReserve.Projected.Fields
