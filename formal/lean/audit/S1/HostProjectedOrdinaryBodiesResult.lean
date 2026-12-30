import HostProjectedOrdinaryBodiesEntry

/-! A successful ordinary dispatch restores ownership, gives a
    typed result and restores exclusive arguments also when there are no
    postconditions. A top-level slice only needs the extra size witness
    when the contract reads its result. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes : List UInt8} {code : Raw.Block} {args : List Value} {m : Goal.Meaning}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair

variable {obs : HostLive.Machine.Obs} {a : HostBox.Request obs}

theorem isUnit {v : Raw.Full.Value} (typed : Static.Has p false f.ret v) (void : f.ret = .Unit) :
    v = Raw.Full.unit := by
  rw [void] at typed
  cases typed with
  | gap impossible => contradiction
  | unit => rfl

variable [law : Goal.Meaning]

def Success (bytes : List UInt8) (p : Schema.Program) (table : Table)
    (f : Func) (a : HostBox.Request obs) :=
  Typed.Mixed.Completed (@Typed.MixedReplay) bytes p a f ∧
  (∀ out, HostReserve.enter p a = .success out →
    Static.Has p false f.ret out.value ∧ (f.ret = .Unit → out.value = Raw.Full.unit) ∧
    Goal.Complete p f out.memory.host.calls.live.store ∧
    TypedReturn p table a f out ∧
    Uniform.Holds p table (Specifications.Bounds.before a.args) f.requires ∧
    Uniform.Holds p table (Ensure.view f a.args out.memory.host.calls.live.store out.value) f.ensures) ∧
  (Ensure.supported f.ret = true ∨ f.ensures ≠ [] → AllPosts.Returned bytes p f a)

theorem finish (ok : AllPosts.verify bytes = some (p,t,ids,fid,table))
    (rules : Transports p table law)
    (idx : p.fns[a.fid]? = some f) (has : f.body = some code)
    (good : Static.Admissible p f a.args)
    (pre : Refinements.Precondition (interpretation p table) p f a.args)
    (done : Typed.Mixed.Completed (@Typed.MixedReplay) bytes p a f) :
    Success bytes p table f a := by
  have live := (AllPosts.checked.mp ok).1
  obtain ⟨_,_,_,_,_,_,_,_,roots,_,_,_,returns,_⟩ := Goal.Carriers.Live.package live
  refine ⟨done,?_,?_⟩
  · intro out run
    have typed := Refinements.returnedType idx run
    refine ⟨typed,isUnit typed,?_,returns a f code out idx has good pre run,
      (entry live).2 a f code out idx has good pre run⟩
    intro j d ex slot
    exact ReturnSlots.Reserved.returned idx run (Goal.exclusiveMem.mp ex) slot
  intro allowed
  obtain ⟨x,_,run,read,replayed,_,truth⟩ := done
  by_cases post : f.ensures = []
  · have ret := allowed.resolve_right (fun no => no post)
    have state := Ensure.state ret (OptionCases.decoded roots).2 idx has good run
    refine ⟨x,run,read,replayed,state,truth,?_,?_,.inl ?_⟩ <;>
      intro c mem <;> simp [post] at mem
  have needs := rules.2 _ _ _ _ idx has pre
  rcases (AllPosts.answers ok rules.1 idx (Option.isSome_iff_exists.mpr ⟨_,has⟩)
      post good needs).1 with valid|⟨_,_,_,limit,_⟩
  · exact valid
  rw [run] at limit
  contradiction

#print axioms isUnit
#print axioms finish
end Makoto.S1.HostReserve.Projected.OrdinaryBodies
