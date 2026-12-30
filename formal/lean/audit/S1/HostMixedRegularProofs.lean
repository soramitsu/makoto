import HostMixedRegular

/-! Extract the settled body rows before the package theorems consume
    them. The rules cover their own decoded specification equations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open HostReserve.VC.Package
variable [m : Meaning] {p : Schema.Program} {bs : List UInt8}

theorem derived {r : Derived.Rule} {level : Nat → Nat}
    (eqs : Raw.Full.Goal.Follows p m) (ok : Derived.verify r level bs = some p) :
    Verified p := by
  simp only [Derived.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,calls,levels,hosts,_,goals⟩,rfl⟩ := ok
  exact ⟨⟨calls,levels,hosts⟩,Derived.settled eqs goals⟩

theorem workspace {rs : List (List WorkspaceRows.Recipe)}
    (eqs : Raw.Full.Goal.Follows p m) (ok : WorkspaceRows.verify bs rs = some p) :
    Verified p := by
  simp only [WorkspaceRows.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,_,_,_,⟨⟨calls,levels⟩,table⟩,_,⟨⟨hosts,_⟩,recog⟩,rfl⟩ := ok
  exact ⟨⟨calls,levels,hosts⟩,WorkspaceRows.settled (WorkspaceModel.Body.equations recog eqs) table⟩

theorem defined {d : WindowsContracts.Defined} (eqs : Raw.Full.Goal.Follows p m)
    (ok : d.complete bs = some p) : Verified p := by
  cases d with
  | search =>
    have hit := (Raw.Full.Goal.Search.checked (bs := bs) (p := p) ok).2
    have all := (Raw.Full.Goal.Search.run hit eqs).2.2.1
    simp only [Raw.Full.Goal.Search.accepts,Bool.and_eq_true] at hit
    obtain ⟨⟨⟨⟨⟨_,calls⟩,levels⟩,_⟩,hosts⟩,_⟩ := hit
    exact ⟨⟨calls,levels,hosts⟩,all⟩
  | workspace =>
    simp only [WindowsContracts.Defined.complete,Workspace.complete,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,read,_,_,rfl⟩ := ok
    exact workspace eqs read
  | mask | divrem | codec | ledger =>
    simp only [WindowsContracts.Defined.complete,Mask.complete,DivRem.complete,
      Codec.complete,Ledger.complete,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,read,_,_,rfl⟩ := ok
    exact derived eqs read

#print axioms derived
#print axioms workspace
#print axioms defined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
