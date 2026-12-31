import HostProjectedGoalQuestions
import HostProjectedClockPackage

/-! The generated equations imply the original caller contract
    for every admitted input and every allocation policy. The same output
    drives both clock players with the full allocation inventory. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

open Cooperative.Network.Typed.Clock
variable {paths : List Path} {bytes : List UInt8} {code : Block}

def Correct [Goal.Meaning] (bytes : List UInt8) (p : Schema.Program)
    (f : Func) (fid r : Nat) : Prop :=
  ∀ {obs : Machine.Obs} (a : Request obs), a.fid = fid →
    (∃ s, StaticVec.arguments p f a.args = some s) →
    Goal.Requires p f a.args → Enough a r →
    ∃ out, entry bytes a = .success out ∧ out.history.length ≤ r ∧
      Static.Has p false f.ret out.value ∧
      Goal.Promises p f a.args out.memory.host.calls.live.store out.value ∧
      Projection.Scheduled bytes p a f out

theorem correct [Goal.Meaning]
    (made : emit bytes fid ids depth n = some (p,f,code,r,paths))
    (all : AllGoals p f paths) : Correct bytes p f fid r := by
  rintro obs a rfl ⟨s,typed⟩ pre enough
  obtain ⟨pass,c,first,price,scan⟩ := emitted made
  obtain ⟨verified,out,run,len,has⟩ := Lengths.succeeds pass typed pre enough
  obtain ⟨read,idx,body,_⟩ := CallsFlow.verified verified
  have atEntry : Raw.beginAt machine p a.fid = some (Flow.initialAt a code) := by
    simp [Raw.beginAt,idx,body,Flow.initialAt,Flow.cursor,Raw.start]
  cases first.symm.trans atEntry
  have room : Room a.budget a.fuel (Flow.initialAt a code) r :=
    ⟨enough.1,by simpa [Flow.initialAt,Flow.cursor] using enough.2.1,
      by simpa [Flow.initialAt,Flow.cursor] using enough.2.2⟩
  obtain ⟨_,aligned⟩ := CallsFlow.opened verified
    (Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2)
  refine ⟨out,run,len,has,?_,Projection.scheduled (Raw.uniqueAt read) idx run⟩
  rw [aligned] at run
  have valid : Valid a.args (start a f s).host.calls.live.store (initial f) :=
    beginAt (StaticVec.unpack typed).1
  obtain ⟨path,mem,same⟩ := resultOrigin price room (fun _ eq => nomatch eq) valid scan run
  exact promises all mem same

#print axioms correct
end Makoto.S1.HostReserve.Projected.Post
