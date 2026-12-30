import HostTypedQuotaPath

/-! A checked handoff has an exact time law on all continuations.
    For the stratified proof it always has a finite worst case.
    For a recurring segment we must also consider an infinite run.
    An ordinary proof cannot reach the scheduler at all. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {a : HostBox.Request obs} {limit : Bool}
    {rest : Driver obs} {x : Node obs} {bs : List UInt8} {n i : Nat}
    {rates : Nat → Nat} {o : Heap.Oracle} {tape : Machine.Tape obs}
    {answers : Bounded.Responses obs} {accept : Raw.Full.Value → Bool} {cut : Pool obs → Bool}

variable [Meaning]

theorem recurring (dec : Raw.decodeAll bs = some p)
    (proof : Prefix p input f rest answers accept cut n)
    (hit : Dispatch.read bs (actual input o tape) = .handoff x) :
    Tasks.Duration.Choice (machine p input.budget o rest) (returns p f (actual input o tape))
      (Tasks.initial input.fid x) := by
  obtain ⟨_,_,init,gen⟩ := proof.start
  have accepted := (entry init dec).mp gen o tape
  rw [hit] at accepted
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at hit
  obtain ⟨g,z,u,h⟩ := Dispatch.handoff.mp hit
  cases Option.some.inj (h.function.symm.trans init.slot)
  exact Tasks.Duration.checkedChoice (proof.coverage o) (proof.again o)
    (Renew.renew (proof.again o) (Tasks.Selection.Terminal.Search.start _ _) (Service.initial h accepted))

def Outcome (p : Schema.Program) (a : HostBox.Request obs) (f : Func) (rest : Driver obs)
    (limit : Bool) (x : Node obs) :=
  let m := machine p a.budget a.oracle rest
  let test := returns p f a
  let s := Tasks.initial a.fid x
  Tasks.Duration.Complete m test s ∧
    (limit = false → ∀ t, Tasks.Reachable m s t → Tasks.Duration.Sharp m test t)

theorem checked (dec : Raw.decodeAll bs = some p)
    (proof : Check p input f rest limit)
    (hit : Dispatch.read bs (actual input o tape) = .handoff x) :
    Outcome p (actual input o tape) f rest limit x := by
  obtain ⟨_,_,_,valid⟩ := sound dec proof
  have good := valid o tape
  dsimp only at good
  rw [hit] at good
  have safety := legal good.1
  rcases proof with basic|⟨rfl,_,_,_,_,seg⟩|⟨graph,inv,tags,goals,steps⟩
  · obtain ⟨_,_,init,gen⟩ := basic
    have accepted := (entry init dec).mp gen o tape
    rw [hit] at accepted
    exact False.elim accepted
  · exact ⟨Tasks.Duration.complete safety (recurring dec seg hit),by simp⟩
  have read : checkStrata bs = some p := by simp [checkStrata,EchoLock.decodeExact,dec,graph,guard]
  have done := (Follows.fromBytes (p := p) (input := input) (rest := rest)
    (f := f) steps read goals).2 o tape
  dsimp only at done
  rw [hit] at done
  obtain ⟨complete,sharp⟩ := Tasks.Duration.funded (test := returns p f (actual input o tape)) ⟨_,paid done⟩
  exact ⟨complete,fun _ => sharp⟩

#print axioms recurring
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Deadline
