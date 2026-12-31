import HostSettlementRows
import HostTypedMixedRows

/-! Connect an independently replayed packet to one requested
    call in its residual set. This yields the dispatch judgment for
    that request only. The other calls at that index still need proofs.
    Every body outside the set retains its original universal row. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Coverage.Transcript.ServiceRows
open Ukehi

variable {ids : List Nat} {packet : Packet} {depth budget : Nat}
    {profile : String} {base : List UInt8} {rows : List (List UInt8)}

theorem outside (read : Generated.Automatic.replay bs profile base rows depth budget =
      some (p,packet,ids)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m → ∀ cursor drivers i, i ∉ ids →
      @Coverage.Transcript.Row m p cursor drivers i := by
  have accepted := (Generated.Automatic.rechecked.mp read).1
  obtain ⟨dec,_,_,left⟩ := Generated.Automatic.accepted.mp accepted
  obtain ⟨uniq,_,model,claims,_⟩ := Generated.Automatic.independent read
  have ordered := (Generated.Automatic.source accepted).2.2.2.1.mp claims
  refine ⟨uniq,model,?_⟩
  intro m law cursor drivers i other
  exact Cooperative.Network.Typed.Mixed.independent law dec ordered left other drivers

def review (bs : List UInt8) (profile : String) (base : List UInt8) (rows : List (List UInt8))
    (depth budget : Nat) (a : HostBox.Request obs) (rest : Driver obs) (answers : Bounded.Responses obs)
    (policy : Sweep.Policy (Node obs) Raw.Full.Value) (heap : SharedHeap.State)
    (test : Raw.Full.Value → Bool) (n : Nat) := do
  let (p,t,ids) ← Generated.Automatic.replay bs profile base rows depth budget
  guard (ids.contains a.fid)
  let pass ← Bounded.Settlement.check bs a rest answers policy heap test n
  guard pass
  return (p,t,ids)

theorem unpack (read : review bs profile base rows depth budget a rest answers policy heap test n =
      some (p,packet,ids)) :
    Generated.Automatic.replay bs profile base rows depth budget = some (p,packet,ids) ∧
    a.fid ∈ ids ∧ Bounded.Settlement.check bs a rest answers policy heap test n = some true := by
  simp only [review,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.contains_iff_mem] at read
  obtain ⟨_,_,_,ran,_,inside,_,ok,_,pass,rfl,rfl,rfl⟩ := read
  exact ⟨ran,inside,pass ▸ ok⟩

variable [Meaning]

theorem requested (read : review bs profile base rows depth budget a rest answers policy heap test n =
      some (p,packet,ids)) (hit : p.fns[a.fid]? = some f)
    (cover : Exact (machine p a.budget a.oracle rest) answers)
    (good : SharedHeap.Good heap) (postcondition : Bounded.SoundResult p f a test) :
    Generated.AllGoals p packet ∧ a.fid ∈ ids ∧
    Result p a f rest false (Dispatch.read bs a) ∧
      ∃ q k, Dispatch.read bs a = .handoff q ∧ k ≤ n ∧
        Sweep.Safe (machine p a.budget a.oracle rest) policy a.oracle test (n-k) a.fid q heap := by
  obtain ⟨checked,mem,pass⟩ := unpack read
  have dec := (Generated.Automatic.accepted.mp (Generated.Automatic.rechecked.mp checked).1).1
  obtain ⟨g,c,t,q,k,h,_,bound,ok⟩ := Bounded.Settlement.unpack dec pass
  cases Option.some.inj (h.function.symm.trans hit)
  have dispatch : Dispatch.read bs a = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
    exact Dispatch.handoff.mpr ⟨_,_,_,h⟩
  obtain ⟨correct,safe⟩ := settled (limit := false) h postcondition cover good ok (allowance h (n-k))
  exact ⟨(Generated.Automatic.independent checked).2.2.2.1,mem,
    by rw [dispatch]; exact correct,q,k,dispatch,bound,safe⟩

#print axioms outside
#print axioms unpack
#print axioms requested
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
