import HostMixedOrdered

/-! The ordinary generator has priority in the shared ordered table.
    When every body has that generator, recover its validity directly
    from the indexed table, including additional local proof duties. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

structure StaticPart (p : Schema.Program) : Prop where
  calls : Calls.accepts handed p = true
  levels : layered p = true
  noHost : Machine.VC.NoHostBodies p = true

structure Ready (p : Schema.Program) : Prop extends StaticPart p where
  generated : ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true →
    (Raw.Full.Goal.goals p f).isSome = true

structure Verified [Meaning] (p : Schema.Program) : Prop extends StaticPart p where
  body : Settled p

variable {p : Schema.Program} {f : Func} {t : Packet} {gs : List Obligation}

theorem retain (gen : Raw.Full.Goal.goals p f = some gs) : EchoProgram.picked p f = some gs := by
  simp only [EchoProgram.picked,HostQuestions.retains p f gen]

variable [Meaning]

theorem functions (ok : Settled p) : Functions p := by
  intro i fn here body
  obtain ⟨xs,made,good⟩ := ok i fn here body
  exact ⟨xs,retain made,good⟩

theorem ready (ok : Verified p) : Ready p := by
  refine ⟨ok.toStaticPart,fun i fn here body => ?_⟩
  obtain ⟨xs,made,_⟩ := ok.body i fn here body
  exact Option.isSome_iff_exists.mpr ⟨xs,made⟩

theorem settled (static : Ready p) (table : Ordered p t) : Settled p := by
  intro i fn here body
  obtain ⟨xs,made⟩ := Option.isSome_iff_exists.mp (static.generated i fn here body)
  obtain ⟨_,_,same,all⟩ := table.atBody here body
  cases Option.some.inj (same.symm.trans (retain made))
  exact ⟨_,made,all⟩

theorem rawCorrect (static : Ready p) (table : Ordered p t) :
    Raw.Full.Goal.Package.Correct p :=
  Raw.Full.Goal.Package.correctOfSettled static.calls static.levels (settled static table)

theorem reserve (static : Ready p) (decl : HostReserve.Bridge.declarations p = true)
    (table : Ordered p t) (next : Nat) : HostReserve.VC.Package.AllGoals p next :=
  HostReserve.VC.Package.finite decl (Machine.VC.Finite.generated static.noHost (rawCorrect static table))

#print axioms retain
#print axioms functions
#print axioms ready
#print axioms settled
#print axioms rawCorrect
#print axioms reserve
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
