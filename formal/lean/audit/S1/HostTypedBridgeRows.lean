import HostTypedBridgeRoute
import HostFlowDynamicGenerated

/-! The call budget is uniform in the tape, observation and allocator
    cursor. Prove the row at the original cursor; do not replace the
    store or the requested starting position with an empty instance. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i fuel : Nat} {children ids : List Nat} {t : Packet}
    {drivers : Drivers}

theorem uniform [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : accepts p i children fuel = true) : EchoReserve.Uniform p i := by
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨selected,closed⟩,leaves⟩,f,idx,⟨independent,test⟩,code,block,scan,path⟩ := ok
  have proof : Chain.Checked p (i::children) i f code (Sequence.allowance (longest p children) code) := by
    intro model
    exact caller ordered selected leaves idx block test path
  intro other fn args good req
  rw [idx] at fn
  cases fn
  refine ⟨2,allowance (longest p children) code,fun input obs w b depth limit n enough => ?_⟩
  have eqs := HostQuestions.Fixed.extendFollows obs closed law
  have agree := HostQuestions.Fixed.extendAgrees p obs m
  have checks := @proof (HostQuestions.Fixed.extend p obs m) eqs obs agree args good
    (EchoReserve.pre independent req) input w b depth limit
  have run := Machine.VC.functionIff.mp (StaticFlow.condition selected (by simp) idx block
    good depth checks (n := n) (by
      intro must
      obtain ⟨room,steps,ticks⟩ := enough must
      exact ⟨⟨fuel,larger (by omega) scan⟩,steps,ticks⟩))
  exact Wrapper.consequence idx run (fun _ _ _ _ h => EchoReserve.post independent h)

theorem slot [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : accepts p i children fuel = true) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i :=
  HostReserve.VC.Package.slotIff.mp
    (EchoReserve.reserve decl (uniform law ordered ok) cursor)

theorem row [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : accepts p i children fuel = true) (cursor : Nat) :
    Row p cursor drivers i :=
  Coverage.Transcript.ordinary (slot law decl ordered ok cursor)

def residual (p : Schema.Program) (choice : Nat → List Nat) (fuel : Nat) (ids : List Nat) :=
  ids.filter fun i => !(accepts p i (choice i) fuel)

theorem reduced (choice : Nat → List Nat)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t) :
    Pending p ids drivers ↔ Pending p (residual p choice fuel ids) drivers := by
  constructor
  · intro full m law cursor i mem
    exact full m law cursor i (List.mem_filter.mp mem).1
  intro rest m law cursor i mem
  letI := m
  cases pass : accepts p i (choice i) fuel with
  | true => exact row law decl ordered pass cursor
  | false => exact rest m law cursor i (List.mem_filter.mpr ⟨mem,by simp [pass]⟩)

theorem declared (ok : Generated.remaining p = some ids) :
    HostReserve.Bridge.declarations p = true := by
  unfold Generated.remaining at ok
  split at ok
  · exact (Receipts.Regular.ready (by assumption)).2.1
  simp only [Plan.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,groups,_⟩ := ok
  exact Plan.declarations groups

#print axioms uniform
#print axioms slot
#print axioms row
#print axioms reduced
#print axioms declared
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout
