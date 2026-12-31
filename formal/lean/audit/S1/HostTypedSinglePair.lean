import HostTypedSingleSource

/-! The paired reader entails independent acceptance for each target.
    Conversely, two successful replays at different resource limits
    must give the same Core, packet, residuals, entry and model table.
    Agreement of the archives themselves remains a separate check. -/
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

theorem separate
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (calls : Evaluations.calls p r ids = true) :
    check .x64 bs prelude xf xs depth budget n = some (p,t,ids,fid,r,x) ∧
    check .arm64 bs prelude yf ys depth budget n = some (p,t,ids,fid,r,y) := by
  have read := (checkedSource ok).1
  have releaseOK := (checkedReleaseIff.mp ok).1
  obtain ⟨_,left,right,docs,first,second,a,b,_⟩ := releaseSource releaseOK
  have schedule := (releaseIff.mp releaseOK).1
  obtain ⟨_,_,_,ls,run,other⟩ := boundRuns (readGoals schedule).1
  obtain ⟨data,printed,complete,one,two⟩ := docs.generated
  exact ⟨checked.mpr ⟨read,calls,(replayIff read).mpr
      ⟨left,a,⟨docs.left,data,printed,complete,one⟩,first,ls,run⟩⟩,
    checked.mpr ⟨read,calls,(replayIff read).mpr
      ⟨right,b,⟨docs.right,data,printed,complete,two⟩,second,ls,other⟩⟩⟩

theorem consistent {q : Schema.Program} {u : Packet} {js : List Nat} {s : Table}
    {d k i steps : Nat} {first second : Target}
    (one : check first bs prelude xf xs depth budget n = some (p,t,ids,fid,r,x))
    (two : check second bs prelude yf ys d steps k = some (q,u,js,i,s,y)) :
    q = p ∧ u = t ∧ js = ids ∧ i = fid ∧ s = r ∧ xs.length = ys.length := by
  obtain ⟨left,m,_⟩ := programIff.mp (checked.mp one).1
  obtain ⟨right,o,_⟩ := programIff.mp (checked.mp two).1
  obtain ⟨rfl,rfl,rfl,iEq⟩ := WindowsPair.determined (framedIff.mp left).1 (framedIff.mp right).1
  have table := (Prod.mk.inj (Option.some.inj (o.symm.trans m))).2
  exact ⟨rfl,rfl,rfl,iEq,(Prod.mk.inj table).2,
    (source one).2.2.2.2.1.trans (source two).2.2.2.2.1.symm⟩

theorem different {q : Schema.Program} {u : Packet} {js : List Nat} {s : Table}
    {d k i steps : Nat} {other : Ofuda.Files.Ledger}
    (one : check .x64 bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    check .arm64 bs prelude file ys d steps k ≠ some (q,u,js,i,s,other) := by
  intro two
  obtain ⟨first,a,_⟩ := verified one
  obtain ⟨second,b,_⟩ := verified two
  cases Option.some.inj (first.decode.symm.trans second.decode)
  have eq : triple .x64 = triple .arm64 := a.symm.trans b
  exact (by decide : triple .x64 ≠ triple .arm64) eq

#print axioms separate
#print axioms consistent
#print axioms different
end Single
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
