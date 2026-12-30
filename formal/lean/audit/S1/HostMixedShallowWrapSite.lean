import HostMixedShallowReady
import HostMixedWrapAdvance

/-! A bodyless constructor or wrapper does not push a call frame.
    Its control is unchanged by lowering the depth with the same
    tick allowance. Registration changes only the ordinary store and
    the auxiliary slot, so it preserves the one-frame difference. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

namespace Wrap
open Offset.Alone
variable {a₀ : Node obs}

def lowerNode (a : Node obs) := {a with data := lower a.data}

theorem turn {site : Constructor.Site} (hit : Called p b a₀ site f g)
    (time : u.steps = b.steps) :
    Constructor.next p u (lowerNode a₀) = Constructor.next p b a₀ := by
  obtain ⟨w,tail,loc,after,top,found⟩ := hit.reads
  have room : a₀.ctrl.ticks < u.steps := time.symm ▸ hit.room
  change (Raw.step Raw.machine p u {} a₀.ctrl).state =
    (Raw.step Raw.machine p b {} a₀.ctrl).state
  simp [Static.fetched' top found room (adv := {}) rfl,
    Static.fetched' top found hit.room (adv := {}) rfl,Raw.plan,Raw.invoke,
    hit.target,hit.bodyless,Raw.act]

theorem registration (mk : make p b a₀ = some j) (time : u.steps = b.steps) (i : Nat) :
    registered p u (lowerNode a₀) j i = lowerNode (registered p b a₀ j i) := by
  obtain ⟨_,_,hit,_⟩ := (Constructor.prepared mk).source
  rw [registered,turn hit time]
  rfl

theorem wrapperEq (mk : make p b a₀ = some j) (time : u.steps = b.steps)
    (depth : a₀.ctrl.saved.length < u.depth) (i : Nat) :
    wrapper p u (registered p u (lowerNode a₀) j i) =
      wrapper p b (registered p b a₀ j i) := by
  obtain ⟨_,_,hit,_⟩ := (Constructor.prepared mk).source
  rw [registration mk time]
  let v := registered p b a₀ j i
  have high : v.ctrl.saved.length < b.depth := by
    change (Constructor.next p b a₀).saved.length < b.depth
    rw [hit.stack]
    exact hit.depth
  have small : (lowerNode v).ctrl.saved.length < u.depth := by
    change (Constructor.next p b a₀).saved.length < u.depth
    rw [hit.stack]
    exact depth
  have same : ∀ site, caller p u (lowerNode v) site = caller p b v site := by
    intro site
    simp only [caller,small,high,time,decide_true]
    rfl
  change wrapper p u (lowerNode v) = wrapper p b v
  simp only [wrapper,same]
  rfl

#print axioms turn
#print axioms registration
#print axioms wrapperEq
end Wrap
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
