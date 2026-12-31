import HostTypedMeaningContracts
import HostTypedMeaningQuestions

/-! Transport the whole execution table without assuming that the
    guarded interpretation satisfies the unguarded equations. Use
    the actual return when a mutable parameter supplies a postcondition
    argument. Preserve the same host tapes, grants and resource bounds. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open Raw.Full.Goal.WindowsMeaning (interpretation)
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}
    {m : Meaning} {r : WindowsMeaning.Table}

theorem returnedUnderGuards (defs : WindowsMeaning.accepts p r = true)
    (law : Goal.Follows p m) (idx : p.fns[a.fid]? = some f)
    (ok : WindowsMeaning.Execution.body p r ids a.fid f = true)
    (good : Static.Admissible p f a.args) (needs : @Requires m p f a.args)
    (done : @Returned obs m bs p a f) : @Returned obs (interpretation p r) bs p a f := by
  obtain ⟨out,run,entry,proof,both⟩ := done
  exact ⟨out,run,entry,WindowsMeaning.Execution.post defs law ok good needs
    (fun _ => WindowsMeaning.Execution.recovered idx run) proof,both⟩

theorem safeUnderGuards (defs : WindowsMeaning.accepts p r = true)
    (law : Goal.Follows p m) (idx : p.fns[a.fid]? = some f)
    (ok : WindowsMeaning.Execution.body p r ids a.fid f = true)
    (good : Static.Admissible p f a.args) (needs : @Requires m p f a.args)
    (proof : @Safe obs m bs p ids a f d) : @Safe obs (interpretation p r) bs p ids a f d := by
  unfold Safe at proof ⊢
  cases dispatch : Dispatch.read bs a with
  | ordinary answer =>
    cases answer with
    | success out =>
      rw [dispatch] at proof
      obtain ⟨run,entry,restored,post,both⟩ := proof
      exact ⟨run,entry,restored,WindowsMeaning.Execution.post defs law ok good needs
        (fun _ => WindowsMeaning.Execution.recovered idx run) post,both⟩
    | rejected why site ticks =>
      rw [dispatch] at proof
      exact proof
  | handoff q =>
    rw [dispatch] at proof
    obtain ⟨job,opened,stop,service⟩ := proof
    obtain ⟨c,t,h,inventory,stock,all⟩ := service
    refine ⟨job,opened,stop,c,t,h,inventory,stock,?_⟩
    intro phase reached
    obtain ⟨first,second,termination,final⟩ := all phase reached
    refine ⟨first,second,termination,fun v done store => ?_⟩
    exact WindowsMeaning.Execution.post defs law ok good needs
      (fun nonjob => (nonjob job).elim) (final v done store)

theorem guardedTable (defs : WindowsMeaning.accepts p r = true)
    (ok : WindowsMeaning.Execution.scan p r ids = true)
    (proof : Correct bs p ids drivers) : @Table (interpretation p r) bs p ids drivers := by
  by_cases recursion : r = .acyclic
  · subst r
    exact (proof.2.2 _ (WindowsMeaning.Bounded.acyclic defs)).2
  obtain ⟨m,law⟩ := proof.2.1
  intro next i f code idx executable args good needs input
  have checked := WindowsMeaning.Execution.atBody ok recursion idx executable
  have pre := WindowsMeaning.Execution.requires checked _ m needs
  obtain ⟨safe,total⟩ := (proof.2.2 m law).2 next i f code idx executable args good pre input
  constructor
  · intro b obs w fuel oracle tape
    exact safeUnderGuards defs law idx checked good pre (safe b obs w fuel oracle tape)
  intro must
  obtain ⟨depth,steps,run⟩ := total must
  refine ⟨depth,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  exact returnedUnderGuards defs law idx checked good pre
    (run b deep long obs w fuel room oracle tape)

#print axioms returnedUnderGuards
#print axioms safeUnderGuards
#print axioms guardedTable
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
