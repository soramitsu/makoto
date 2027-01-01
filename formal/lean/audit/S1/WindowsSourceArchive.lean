import WindowsSourceVerified

/-! The validity predicate used by the source theorem agrees with the
    original public obligations on the actual generated domain. The
    certificate reader supplies that premise without proof search. -/
namespace Makoto.S1.WindowsSource
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}


theorem sameGoals (raw : program bs 2 108 64 = some (p,t,ids,fid,r)) :
    Generated.AllGoals p t ↔ AllGoals p t := by
  have complete := completeIff (programIff.mp raw).2.1
  constructor
  · intro valid m law g mem
    exact complete.mpr valid m law g (List.mem_append_left _ mem)
  intro goals
  intro m law g mem
  exact Carriers.Live.entails (goals m law g mem)

theorem regenerated (read : translate bs = some (p,t,ids,fid,r)) :
    Generated.AllGoals p t → Correct bs p :=
  fun goals => sound read ((sameGoals (translation.mp read).1).mp goals)

def accepts (target : Single.Target) (bs prelude file : Bytes) (cs : List Bytes) := do
  let out ← Single.check target bs prelude file cs 2 108 64
  let (p,t,ids,fid,_,_) := out
  guard ((Specifications.Demands.Typed.Roots.check bs ids).isSome && Supported p t ids fid)
  return out

variable {target : Single.Target}

theorem acceptsIff :
    accepts target bs prelude xf xs = some (p,t,ids,fid,r,x) ↔
    Single.check target bs prelude xf xs 2 108 64 = some (p,t,ids,fid,r,x) ∧
    (Specifications.Demands.Typed.Roots.check bs ids).isSome = true ∧ Supported p t ids fid = true := by
  simp only [accepts,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,_,read,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,ok⟩
  rintro ⟨read,ok⟩
  exact ⟨_,_,_,_,_,_,read,(),ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem archive (ok : accepts target bs prelude xf xs = some (p,t,ids,fid,r,x)) :
    translate bs = some (p,t,ids,fid,r) ∧ Ofuda.Files.Bound bs xf xs x ∧
    x.header.target = Single.triple target ∧ xs.length = (published t).length ∧
    Generated.AllGoals p t ∧ AllGoals p t ∧ Correct bs p := by
  obtain ⟨check,roots,scope⟩ := acceptsIff.mp ok
  obtain ⟨raw,calls,_⟩ := Single.checked.mp check
  obtain ⟨_,_,_,_,count,goals,_⟩ := Single.source check
  obtain ⟨bound,tag,_⟩ := Single.verified check
  have read := translation.mpr ⟨raw,calls,roots,scope⟩
  exact ⟨read,bound,tag,count,goals,(sameGoals raw).mp goals,regenerated read goals⟩

#print axioms sameGoals
#print axioms regenerated
#print axioms acceptsIff
#print axioms archive
end Makoto.S1.WindowsSource
