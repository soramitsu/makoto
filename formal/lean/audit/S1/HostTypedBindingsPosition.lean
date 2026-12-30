import HostTypedBindingsWindows

/-! Starting at any published source claim, recover the two actual
    addressed witnesses at the same index and their canonical replay.
    Derive lengths from the checks so no extra inventory premise is
    needed in either direction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi CoreVC.Native
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

theorem boundRuns (ok : boundScheduled bs xf xs yf ys depth budget slice n =
    some (p,t,ids,x,y,fid)) :
    Ofuda.Files.Bound bs xf xs x ∧ Ofuda.Files.Bound bs yf ys y ∧
    Ofuda.paired x.header y.header = true ∧
    ∃ ls, Ofuda.verify bs xf xs depth budget = some (p,t,ids,x.header,ls) ∧
      Ofuda.verify bs yf ys depth budget = some (p,t,ids,y.header,ls) := by
  obtain ⟨run,files⟩ := readBound ok
  obtain ⟨a,b,pair,_⟩ := Ofuda.Files.checked files
  have qual := (readScheduled run).1
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at qual
  obtain ⟨_,_,_,_,_,reader,_,_,rfl,rfl,rfl,rfl,rfl⟩ := qual
  obtain ⟨ls,left,right,_⟩ := runs reader
  exact ⟨a,b,pair,ls,left,right⟩

theorem boundCounts (ok : boundScheduled bs xf xs yf ys depth budget slice n =
    some (p,t,ids,x,y,fid)) :
    xs.length = (Discharged.published t).length ∧ ys.length = (Discharged.published t).length ∧
    x.header.entries.length = (Discharged.published t).length ∧
    y.header.entries.length = (Discharged.published t).length := by
  obtain ⟨a,b,_,_,left,right⟩ := boundRuns ok
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := Ofuda.source left
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := Ofuda.source right
  exact ⟨a.size.trans u,b.size.trans v,u,v⟩

theorem boundPosition {i : Nat} {g : Ukehi.Claim}
    (ok : boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid))
    (pos : (Discharged.published t)[i]? = some g) :
    ∃ r s a b ca cb, x.header.entries[i]? = some r ∧ y.header.entries[i]? = some s ∧
      Ofuda.publicEntry s = Ofuda.publicEntry r ∧
      xs[i]? = some a ∧ ys[i]? = some b ∧
      SHA256.tagged "evidence" a = some r.evidence ∧
      SHA256.tagged "evidence" b = some s.evidence ∧
      EvidenceRead.read a = some ca ∧ EvidenceRead.read b = some cb ∧
      EvidenceWire.canonical ca = some a ∧ EvidenceWire.canonical cb = some b ∧
      ca.toExpected = x.header.ask r ∧ cb.toExpected = y.header.ask s ∧
      replayClaim p x.header.profile x.header.base a g = true ∧
      replayClaim p y.header.profile y.header.base b g = true ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨u,v,pair,ls,left,right⟩ := boundRuns ok
  have here : i < x.header.entries.length := by
    rw [(boundCounts ok).2.2.1]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  have hx := List.getElem?_eq_getElem here
  obtain ⟨s,_,_,a,b,ca,cb,hy,same,_,_,_,_,source,_,ha,hb,rest⟩ :=
    Ofuda.bothAt pair left right hx
  cases Option.some.inj (source.symm.trans pos)
  exact ⟨_,s,a,b,ca,cb,hx,hy,same,ha,hb,u.address hx ha,v.address hy hb,rest⟩

#print axioms boundRuns
#print axioms boundCounts
#print axioms boundPosition
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
