import HostTypedGoalCheck

/-! Compose the independent statement pass with the bound scheduler.
    A published claim has one regenerated statement and two addressed
    evidence files at exactly the same public position. -/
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
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

def goalScheduled (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (depth budget slice n : Nat) :
    Option (Schema.Program × Packet × List Nat × Ofuda.Files.Ledger × Ofuda.Files.Ledger × Nat) := do
  let (p,t,ids,x,y,fid) ← boundScheduled bs xf xs yf ys depth budget slice n
  guard (Ofuda.Files.goals p t x)
  return (p,t,ids,x,y,fid)

theorem goalIff :
    goalScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) ↔
    boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) ∧
    Ofuda.Files.goals p t x = true := by
  simp only [goalScheduled,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,_,bound,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨bound,ok⟩
  rintro ⟨bound,ok⟩
  exact ⟨_,_,_,_,_,_,bound,(),ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The independent checker need not be given the scheduler's
    already-decoded program, packet, or either ledger. -/
theorem bindGoals {q : Schema.Program} {u : Packet} {a b : Ofuda.Files.Ledger}
    (bound : boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid))
    (pass : Ofuda.Files.goalCheck bs xf yf = some (q,u,a,b)) :
    goalScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) := by
  obtain ⟨left,_,_,_,run,_⟩ := boundRuns bound
  obtain ⟨_,same,_,gen,_⟩ := Ofuda.source run
  obtain ⟨input,made,read,_,_,_,_,ok⟩ := Ofuda.Files.goalCheckIff.mp pass
  have eq := (same q).mp (Raw.represents input)
  subst q
  cases Option.some.inj (gen.symm.trans made)
  cases Option.some.inj (left.decode.symm.trans read)
  exact goalIff.mpr ⟨bound,ok⟩

theorem readGoals
    (ok : goalScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid)) :
    boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid) ∧
    Ofuda.Files.goalCheck bs xf yf = some (p,t,x,y) := by
  obtain ⟨bound,pass⟩ := goalIff.mp ok
  obtain ⟨_,files⟩ := readBound bound
  obtain ⟨a,b,pair,_,defs,pre⟩ := Ofuda.Files.checked files
  obtain ⟨_,_,_,_,left,_⟩ := boundRuns bound
  have replay := (Ofuda.verified.mp left).2.2.2
  have input := (Automatic.accepted.mp (Automatic.rechecked.mp replay).1).1
  exact ⟨bound,Ofuda.Files.goalCheckIff.mpr
    ⟨input,(Ofuda.source left).2.2.2.1,a.decode,b.decode,pair,defs,pre,pass⟩⟩

theorem goalPosition {i : Nat} {g : Ukehi.Claim}
    (ok : goalScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid))
    (pos : (Discharged.published t)[i]? = some g) :
    ∃ k text r s a b ca cb, Canonical.statement p (k,g) = some text ∧
      k.id = r.id ∧ k.cls = r.cls ∧
      x.header.entries[i]? = some r ∧ y.header.entries[i]? = some s ∧
      Ofuda.publicEntry s = Ofuda.publicEntry r ∧
      SHA256.tagged "goal" (Ofuda.Files.goalBytes x text) = some r.goal ∧
      SHA256.tagged "goal" (Ofuda.Files.goalBytes y text) = some s.goal ∧
      xs[i]? = some a ∧ ys[i]? = some b ∧
      SHA256.tagged "evidence" a = some r.evidence ∧
      SHA256.tagged "evidence" b = some s.evidence ∧
      EvidenceRead.read a = some ca ∧ EvidenceRead.read b = some cb ∧
      EvidenceWire.canonical ca = some a ∧ EvidenceWire.canonical cb = some b ∧
      ca.toExpected = x.header.ask r ∧ cb.toExpected = y.header.ask s ∧
      replayClaim p x.header.profile x.header.base a g = true ∧
      replayClaim p y.header.profile y.header.base b g = true ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨bound,pass⟩ := readGoals ok
  obtain ⟨_,_,_,hx,hy⟩ := Ofuda.Files.checkedGoals pass
  obtain ⟨_,_,_,ls,left,right⟩ := boundRuns bound
  obtain ⟨r,s,a,b,ca,cb,pr,ps,same,rest⟩ := boundPosition bound pos
  obtain ⟨k,_,_,_,line,id,cls,src,_⟩ := Ofuda.atPosition left pr
  cases Option.some.inj (src.symm.trans pos)
  obtain ⟨text,written,one⟩ := Ofuda.Files.addressAt hx (Ofuda.verified.mp left).2.2.1 line pr
  obtain ⟨other,again,two⟩ := Ofuda.Files.addressAt hy (Ofuda.verified.mp right).2.2.1 line ps
  cases Option.some.inj (written.symm.trans again)
  exact ⟨k,text,r,s,a,b,ca,cb,written,id,cls,pr,ps,same,one,two,rest⟩

#print axioms goalIff
#print axioms bindGoals
#print axioms readGoals
#print axioms goalPosition
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
