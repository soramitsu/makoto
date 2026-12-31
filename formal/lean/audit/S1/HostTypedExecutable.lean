import HostTypedSlice

/-! Check the executable directly from Core. A successful search has
    one entry, one logical packet and one residual table, independently
    of the search bounds. No receipt or observer data enters this check. -/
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

def executable (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat) := do
  let (p,t,ids) ← inspect bs depth budget 19
  let i ← root p n
  guard (Typed.Clock.Package.mainCheck p i && launches bs ids)
  return (p,t,ids,i)

theorem executableIff :
    executable bs depth budget n = some (p,t,ids,fid) ↔
    inspect bs depth budget 19 = some (p,t,ids) ∧ root p n = some fid ∧
    Typed.Clock.Package.mainCheck p fid = true ∧ launches bs ids = true := by
  simp only [executable,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,read,_,entry,_,both,rfl,rfl,rfl,rfl⟩
    exact ⟨read,entry,both⟩
  rintro ⟨read,entry,both⟩
  exact ⟨_,_,_,read,_,entry,(),both,rfl,rfl,rfl,rfl⟩

theorem determined {d b k i : Nat} {q : Schema.Program} {u : Packet} {js : List Nat}
    (one : executable bs depth budget n = some (p,t,ids,fid))
    (two : executable bs d b k = some (q,u,js,i)) :
    q = p ∧ u = t ∧ js = ids ∧ i = fid := by
  obtain ⟨read,entry,_⟩ := executableIff.mp one
  obtain ⟨other,atRoot,_⟩ := executableIff.mp two
  have here := (entryChecked read entry).1
  have there := (entryChecked other atRoot).1
  obtain ⟨dec,gen,_,rest⟩ := Automatic.accepted.mp (inspected.mp read).1
  obtain ⟨decoded,made,_,left⟩ := Automatic.accepted.mp (inspected.mp other).1
  cases Option.some.inj (decoded.symm.trans dec)
  exact ⟨rfl,Option.some.inj (made.symm.trans gen),Option.some.inj (left.symm.trans rest),
    Option.some.inj (there.symm.trans here)⟩

theorem releaseExecutable
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid)) :
    executable bs depth budget n = some (p,t,ids,fid) ∧ Generated.AllGoals p t := by
  obtain ⟨run,_,valid,start⟩ := releaseIff.mp ok
  obtain ⟨paired,entry,_⟩ := readScheduled (readBound (readGoals run).1).1
  obtain ⟨read,goals⟩ := fromPair paired
  exact ⟨executableIff.mpr ⟨(exactSlice.mp read).1,entry,valid,start⟩,goals⟩

#print axioms executableIff
#print axioms determined
#print axioms releaseExecutable
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
