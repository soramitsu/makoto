import HostTypedMixedDirect
import HostTypedMixedReplay
import HostTypedStatsTypes
import HostTypedSpans
import HostProjectedEnsureObserver

/-! Recover all required domains from a successful run of the
    allocating engine. Result slices would require a separate size
    check. Mutable argument slices use the original size proof. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : WindowsContracts.Route}

open Cooperative.Network
variable {obs : HostLive.Machine.Obs} {a : HostBox.Request obs} {code : Raw.Block}

def supported (ty : Schema.Ty) : Bool :=
  match ty with
  | .Slice _ => false
  | _ => true

def verify (bytes observer : List UInt8) (r : WindowsContracts.Route) (i : Nat) :
    Option (Schema.Program × Func × List Goal.Obligation) := do
  let (p,f,gs) ← observe bytes observer (.ordinary r) i
  guard (supported f.ret && LoanLengths.scan p)
  return (p,f,gs)

theorem state [Goal.Meaning] {ans : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}
    (ret : supported f.ret = true) (sizes : LoanLengths.scan p = true)
    (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (ok : HostReserve.enter p a = .success ans) :
    State p f a.args ans.memory.host.calls.live.store ans.value := by
  refine ⟨Goal.suits good,Goal.WindowsMeaning.Refinements.returnedType idx ok,
    ?_,?_,LoanLengths.spans sizes idx body good ok⟩
  · intro ty eq
    rw [eq] at ret
    contradiction
  intro j d ex slot
  exact ReturnSlots.Reserved.returned idx ok (Goal.exclusiveMem.mp ex) slot

variable [Goal.Meaning]

def Answered (bytes : List UInt8) (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :=
  ∃ ans, HostReserve.enter p a = .success ans ∧ HostReserve.entry bytes a = .success ans ∧
    Typed.MixedReplay p a ans ∧
    State p f a.args ans.memory.host.calls.live.store ans.value ∧
    Goal.Promises p f a.args ans.memory.host.calls.live.store ans.value ∧
    ∀ c ∈ f.ensures, Reads p (view f a.args ans.memory.host.calls.live.store ans.value) c.prop

theorem delivered (made : emit p f = some gs) (all : Duty.Valid p gs)
    (ret : supported f.ret = true) (sizes : LoanLengths.scan p = true)
    (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (pre : Goal.Requires p f a.args)
    (ok : Typed.Mixed.Completed (@Typed.MixedReplay) bytes p a f) :
    Answered bytes p f a := by
  obtain ⟨ans,_,run,entry,replay,_,post⟩ := ok
  have final := state ret sizes idx body good run
  exact ⟨ans,run,entry,replay,final,post,safe (contract made all final pre) post⟩

#print axioms state
#print axioms delivered
end Makoto.S1.HostReserve.Projected.Ensure
