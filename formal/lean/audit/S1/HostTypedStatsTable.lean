import HostTypedStatsPost
import HostTypedMeaningScheduled

/-! Use actual field reads throughout the execution contract, including
    the two preconditions, the result of the constructor and the final
    contents of mutable arguments. Keep the scheduler and resource
    conclusions of the original table under the same interpretation. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
open Raw.Full.Goal.WindowsMeaning.Refinements
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {a : HostBox.Request obs} {m : Meaning}
    {d : Driver obs} {drivers : Coverage.Drivers}

def FieldsSafe (m : Meaning) (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (a : HostBox.Request obs) (f : Func) (d : Driver obs) :=
  @Safe obs m bs p ids a f d ∧
  (∀ out, HostReserve.enter p a = .success out →
    Postcondition m p f a.args out.memory.host.calls.live.store out.value) ∧
  ∀ q, Dispatch.read bs a = .handoff q →
    ∃ c t, Opening p a q f c t ∧
      ∀ phase, Reach p f a d (origin a f c t) phase →
        ∀ v, phase = .jobs (.exit v) → ∀ store, Postcondition m p f a.args store v

def FieldsReturned (m : Meaning) (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) :=
  ∃ out, HostReserve.enter p a = .success out ∧ HostReserve.entry bs a = .success out ∧
    Postcondition m p f a.args out.memory.host.calls.live.store out.value ∧ Predicted p a out

def Fields (m : Meaning) (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) : Prop :=
  ∀ next i (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Precondition m p f args →
      (∀ c ∈ f.requires, WindowsMeaning.Refinements.ordinary c.prop = false →
        ∃ arg, args[0]? = some arg ∧ Goal.exclusive f 0 = true ∧
          StatsRefinement.Valid p 2 arg ∧ localRead arg c.prop = some true) ∧
      ∀ input,
        (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
          let init : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
          FieldsSafe m bs p ids (actual init oracle tape) f (drivers obs init)) ∧
        (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
          depth ≤ b.depth → steps ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle (tape : Machine.Tape obs),
            FieldsReturned m bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f)

theorem fieldsSafe (ok : WindowsMeaning.Refinements.body p ids a.fid f = true)
    (idx : p.fns[a.fid]? = some f) (good : Static.Admissible p f a.args)
    (proof : @Safe obs m bs p ids a f d) : FieldsSafe m bs p ids a f d := by
  refine ⟨proof,?_,?_⟩
  · intro out run
    unfold Safe at proof
    cases dispatch : Dispatch.read bs a with
    | ordinary answer =>
      cases answer with
      | success z =>
        rw [dispatch] at proof
        obtain ⟨same,_,_,post,_⟩ := proof
        cases run.symm.trans same
        exact checkedPost ok idx good run post
      | rejected why site ticks =>
        rw [dispatch] at proof
        obtain ⟨_,_,⟨_,_,_,rejected,_⟩,_⟩ := proof
        cases run.symm.trans rejected
    | handoff q =>
      rw [dispatch] at proof
      cases run.symm.trans proof.2.2.1
  intro q dispatch
  unfold Safe at proof
  rw [dispatch] at proof
  obtain ⟨job,_,_,service⟩ := proof
  obtain ⟨c,t,opened,_,_,all⟩ := service
  exact ⟨c,t,opened,fun phase path v exit store =>
    ordinaryPost ok job ((all phase path).2.2.2 v exit store)⟩

theorem fieldsReturned (ok : WindowsMeaning.Refinements.body p ids a.fid f = true)
    (idx : p.fns[a.fid]? = some f) (good : Static.Admissible p f a.args)
    (proof : @Returned obs m bs p a f) : FieldsReturned m bs p a f := by
  obtain ⟨out,run,entry,post,both⟩ := proof
  exact ⟨out,run,entry,checkedPost ok idx good run post,both⟩

theorem fields (ok : WindowsMeaning.Refinements.scan p ids = true)
    (proof : @Table m bs p ids drivers) : Fields m bs p ids drivers := by
  intro next i f code idx has args good pre
  have checked := atBody ok idx has
  refine ⟨incoming checked idx good pre,?_⟩
  intro input
  obtain ⟨safe,total⟩ := proof next i f code idx has args good (WindowsMeaning.Refinements.pre pre) input
  constructor
  · intro b obs w fuel oracle tape
    exact fieldsSafe checked idx good (safe b obs w fuel oracle tape)
  intro must
  obtain ⟨depth,steps,run⟩ := total must
  refine ⟨depth,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  exact fieldsReturned checked idx good (run b deep long obs w fuel room oracle tape)

#print axioms fieldsSafe
#print axioms fieldsReturned
#print axioms fields
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
