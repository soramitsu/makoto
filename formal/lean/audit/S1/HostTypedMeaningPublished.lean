import HostTypedMeaningPacket

/-! Interpret the addressed propositions with the very table selected
    by the companion pass. Supply every declaration binder with its
    correct carrier, preserving the original name. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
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
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning

variable {q : Schema.Program} {u : Packet} {r : Table}

theorem releaseInterpreted
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (run : WindowsMeaning.Bounded.check bs = some (q,u,r)) :
    q = p ∧ u = t ∧ WindowsMeaning.check bs = some (p,r) ∧
    Carriers.check bs 64 = some (p,t) ∧ WindowsMeaning.Bounded.Exact p r t := by
  obtain ⟨same,_,_,_,_,_,_,_,_,gen,proofs⟩ := releaseSource ok
  obtain ⟨read,made,_⟩ := WindowsMeaning.Bounded.inspected run
  have eq := (same q).mp (Raw.represents (WindowsMeaning.inspected read).1)
  subst q
  cases Option.some.inj (gen.symm.trans made)
  exact ⟨rfl,rfl,read,WindowsMeaning.Bounded.carrierCheck run,WindowsMeaning.Bounded.transferred run proofs⟩

theorem statementMeaning {i : Nat} {c : Ukehi.Claim}
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (run : WindowsMeaning.Bounded.check bs = some (q,u,r))
    (pos : (Discharged.published t)[i]? = some c) :
    ∃ key text a b, Canonical.statement p (key,c) = some text ∧
      key.id = a.id ∧ key.cls = a.cls ∧
      x.header.entries[i]? = some a ∧ y.header.entries[i]? = some b ∧
      Ofuda.publicEntry b = Ofuda.publicEntry a ∧
      SHA256.tagged "goal" (Ofuda.Files.goalBytes x text) = some a.goal ∧
      SHA256.tagged "goal" (Ofuda.Files.goalBytes y text) = some b.goal ∧
      Carriers.Supplied p (Carriers.variables c) ∧ WindowsMeaning.Bounded.Holds p r c := by
  obtain ⟨_,_,_,_,_,all⟩ := releaseInterpreted ok run
  obtain ⟨key,text,a,b,_,_,_,_,declared,id,cls,first,second,pair,left,right,_⟩ :=
    goalPosition (releaseIff.mp ok).1 pos
  exact ⟨key,text,a,b,declared,id,cls,first,second,pair,left,right,
    all c (List.mem_append_left _ (List.mem_of_getElem? pos))⟩

#print axioms releaseInterpreted
#print axioms statementMeaning
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
