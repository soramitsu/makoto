import HostTypedSinglePair

/-! For each published obligation recover its canonical statement,
    original evidence bytes, regenerated identities and validity in
    both the original and guarded domains from this archive alone. -/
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
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

namespace Single
open CoreVC.Native
variable {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}

variable {target : Target}

theorem position {i : Nat} {g : Ukehi.Claim}
    (ok : check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h))
    (pos : (Discharged.published t)[i]? = some g) :
    ∃ k text entry raw c, Canonical.statement p (k,g) = some text ∧
      k.id = entry.id ∧ k.cls = entry.cls ∧ h.header.entries[i]? = some entry ∧
      SHA256.tagged "goal" (Ofuda.Files.goalBytes h text) = some entry.goal ∧
      rows[i]? = some raw ∧ SHA256.tagged "evidence" raw = some entry.evidence ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      c.toExpected = h.header.ask entry ∧ replayClaim p h.header.profile h.header.base raw g = true ∧
      (∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g) ∧
      Carriers.Supplied p (Carriers.variables g) ∧ WindowsMeaning.Bounded.Holds p r g := by
  obtain ⟨binding,_,_,labels,ls,run⟩ := verified ok
  have count := (Ofuda.source run).2.2.2.2.2.2.2.1
  have inside : i < h.header.entries.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  have atEntry := List.getElem?_eq_getElem inside
  obtain ⟨k,_,raw,c,line,id,cls,src,atFile,read,encoded,head,replayOK,meaning⟩ :=
    Ofuda.atPosition run atEntry
  cases Option.some.inj (src.symm.trans pos)
  obtain ⟨text,printed,tag⟩ := Ofuda.Files.addressAt labels (Ofuda.verified.mp run).2.2.1 line atEntry
  obtain ⟨_,_,_,_,_,_,_,_,_,proof,_⟩ := source ok
  have all := proof.2.1.2 g (List.mem_append_left _ (List.mem_of_getElem? pos))
  exact ⟨k,text,_,raw,c,printed,id,cls,atEntry,tag,atFile,binding.address atEntry atFile,
    read,encoded,head,replayOK,meaning,all⟩

#print axioms position
end Single
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
