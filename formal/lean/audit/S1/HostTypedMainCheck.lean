import HostTypedClockBound

/-! Check the decoded entry itself, before specializing the typed package contract. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}

def mainCheck (p : Schema.Program) (fid : Nat) : Bool :=
  p.entry == some fid && (p.fns[fid]?).any fun f =>
    f.body.isSome && f.params.isEmpty && f.requires.isEmpty

theorem opened (ok : mainCheck p fid = true) :
    p.entry = some fid ∧ ∃ f code, p.fns[fid]? = some f ∧ f.body = some code ∧
    f.params = [] ∧ f.requires = [] ∧ Static.Admissible p f [] ∧
    ∀ m : Meaning, @Requires m p f [] := by
  simp only [mainCheck,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,Option.isSome_iff_exists,
      List.isEmpty_iff] at ok
  obtain ⟨entry,f,idx,⟨⟨body,has⟩,params⟩,pre⟩ := ok
  refine ⟨entry,f,body,idx,has,params,pre,?_,?_⟩
  · exact ⟨by simp [params],by simp,by simp,by simp⟩
  · intro m
    letI : Meaning := m
    simp [Requires,Within,pre]

#print axioms opened
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
