import WindowsSourceGoals

/-! Proof search is an optional way to establish validity. Its successes
    are checked against the program and packet returned by translation. -/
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

def verifyWith (s : Method) (bs : List UInt8) := do
  let out ← translate bs
  guard (clears s bs out.1 out.2.1)
  return out

def verify (bs : List UInt8) := verifyWith (Arithmetic.method 6 3) bs

theorem accepted {s : Method} : verifyWith s bs = some (p,t,ids,fid,r) ↔
    translate bs = some (p,t,ids,fid,r) ∧ clears s bs p t = true := by
  simp only [verifyWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,read,_,proved,rfl⟩
    exact ⟨read,proved⟩
  rintro ⟨read,proved⟩
  exact ⟨_,read,(),proved,rfl⟩

theorem discharges {s : Method} (ok : verifyWith s bs = some (p,t,ids,fid,r)) :
    translate bs = some (p,t,ids,fid,r) ∧ AllGoals p t := by
  obtain ⟨read,proof⟩ := accepted.mp ok
  have full := provedFromCore (translation.mp read).1 proof
  exact ⟨read,fun m laws c mem => full m laws c (List.mem_append_left _ mem)⟩

theorem previous (ok : verify bs = some (p,t,ids,fid,r)) :
    AllPosts.verify bs = some (p,t,ids,fid,r) := by
  obtain ⟨read,proof⟩ := accepted.mp ok
  obtain ⟨programOK,calls,roots,supported⟩ := translation.mp read
  simp only [Supported,Bool.and_eq_true] at supported
  exact AllPosts.checked.mpr ⟨decided.mpr ⟨programOK,calls,roots,proof⟩,supported.1.1⟩

#print axioms accepted
#print axioms discharges
#print axioms previous
end Makoto.S1.WindowsSource
