import WindowsRetryCases
import WindowsLaunchCheck

/-! Every ordinary launch marked mayDiverge accepted here is covered by the
    adaptive retry theorem. There is no fairness assumption on the
    host. The service entry is handled separately. -/
namespace Makoto.S1.WindowsSource.Launch.Retry
open Schema Raw.Full HostLive HostReserve HostReserve.Bridge
open GateRaw GateRaw.Entry GateRaw.Entry.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

variable {bs : List UInt8} {p : Schema.Program} {h : Func}
    {obs : Obs} {world : World} {tape : Machine.Tape obs}
    {ctl : Raw.Config Raw.Window} {next steps fuel : Nat} {o : HostBox.Oracle}

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open ValidatorBridge.Flow.Joins.Standalone (Audit)
variable {ids : List Nat} {fid : Nat} {t : Packet} {r : Goal.WindowsMeaning.Table} {a : Audit}

def covers (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  (entries p ids fid).all fun row =>
    !row.1.mayDiverge || (decide (row.2 = 6) && absent p && GateRaw.Entry.verify bs)

def All (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∀ f j, (f,j) ∈ entries p ids fid → f.mayDiverge = true →
    j = fid ∧ fid = 6 ∧ Outcomes bs f ∧
      ∀ (v : Obs) w (rs : Machine.Tape v), Behavior bs f w rs

theorem retry (read : Raw.decodeAll bs = some p) (idx : p.entry = some fid)
    (checked : covers bs p ids fid = true) : All bs p ids fid := by
  intro g j slot partialFn
  have guard := List.all_eq_true.mp checked (g,j) slot
  simp only [partialFn, Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨⟨rfl,free⟩,verify⟩ := guard
  obtain ⟨fn,root,whereAt,rule⟩ := source read free verify
  cases Option.some.inj (idx.symm.trans root)
  have inBody := (HostReserve.Projected.OrdinaryBodies.member.mp (List.mem_filter.mp slot).1).1
  cases Option.some.inj (whereAt.symm.trans inBody)
  exact ⟨rfl,rfl,outcomes rule,rule⟩

theorem fromBytes (ok : Launch.check bs = some (p,t,ids,fid,r,a))
    (gate : covers bs p ids fid = true) :
    Correct bs p ∧ Finished bs p ids fid ∧ All bs p ids fid := by
  obtain ⟨_,_,result,_,total⟩ := launched ok
  obtain ⟨_,_,idx,_⟩ := result.2.2
  exact ⟨result.1,total,retry result.1.1 idx gate⟩

#print axioms retry
#print axioms fromBytes
end Makoto.S1.WindowsSource.Launch.Retry
