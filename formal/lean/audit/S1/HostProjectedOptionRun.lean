import HostProjectedOptionObserver

/-! Join the generated checks to actual successful runs, including
    a domain and rank witness for every original recursive occurrence.
    Keep the interpretation of the declarations universally quantified. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : WindowsContracts.Route}

open Cooperative.Network Goal.WindowsMeaning Goal.WindowsMeaning.Specifications.Demands.Typed
variable {obs : HostLive.Machine.Obs} {a : HostBox.Request obs} {code : Raw.Block}

structure Evidence (bytes : List UInt8) (p : Schema.Program) (f : Func)
    (gs : List Goal.Obligation) : Prop where
  made : emit p f = some gs
  ret : Ensure.supported f.ret = true
  plain : f.requires.all (fun c => Refinements.ordinary c.prop) = true
  roots : ∃ is table, Roots.check bytes is = some (p,table)

variable [m : Goal.Meaning]

def Answered (bytes : List UInt8) (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :=
  ∃ ans, HostReserve.enter p a = .success ans ∧ HostReserve.entry bytes a = .success ans ∧
    Typed.MixedReplay p a ans ∧
    Ensure.State p f a.args ans.memory.host.calls.live.store ans.value ∧
    Goal.Promises p f a.args ans.memory.host.calls.live.store ans.value ∧
    ∀ c ∈ f.ensures,
      let u := Ensure.view f a.args ans.memory.host.calls.live.store ans.value
      Reads p u c.prop ∧ Roots.Starts p m u c.prop

theorem delivered (law : Goal.Follows p m) (evidence : Evidence bytes p f gs)
    (all : Duty.Valid p gs) (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (pre : Goal.Requires p f a.args)
    (ok : Typed.Mixed.Completed (@Typed.MixedReplay) bytes p a f) :
    Answered bytes p f a := by
  obtain ⟨ans,_,run,entry,replay,_,post⟩ := ok
  obtain ⟨_,_,checked⟩ := evidence.roots
  have final := Ensure.state evidence.ret (decoded checked).2 idx body good run
  have needs : Refinements.Precondition m p f a.args := by
    refine ⟨pre.1,?_⟩
    intro c mem
    rw [if_pos (List.all_eq_true.mp evidence.plain c mem)]
    exact pre.2 c mem
  refine ⟨ans,run,entry,replay,final,post,?_⟩
  intro c mem
  exact ⟨contract law evidence.made all good final pre post c mem,
    Roots.postcondition checked idx body good needs run mem⟩

#print axioms delivered
end Makoto.S1.HostReserve.Projected.OptionCases
