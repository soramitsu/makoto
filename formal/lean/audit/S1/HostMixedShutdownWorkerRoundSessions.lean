import HostMixedShutdownWorkerRoundSchedule
import HostMixedRuntime

/-! Discharge the concrete scheduler duties for a decoded Echo
    handoff. Both the initial pool and the driver are fixed by the
    supplied request, observation, heap oracle and reply tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

namespace Schedule
open HostReserve.VC (actual)
variable {p : Schema.Program} {bs : List UInt8} {drivers : Drivers}
    {a : HostReserve.VC.Input} {obs : Machine.Obs} {o : Heap.Oracle}
    {rs : Machine.Tape obs} {q : Node obs}

def pool (tag : Nat) (q : Node obs) : Pool obs :=
  ⟨Tasks.Table.empty.push (.live tag q),Tasks.Table.empty⟩

def Sessions (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) :=
  ∀ (a : HostReserve.VC.Input), a.fid = 10 → a.args = [] → ∀ obs o (rs : Machine.Tape obs) q,
    Dispatch.read bs (actual a o rs) = .handoff q →
    Replayed (machine p a.budget o (drivers obs a)) (pool a.fid q)

theorem sessions (source : echo bs = some p) (cert : Certified bs p drivers) :
    Sessions bs p drivers := by
  intro a id args obs o rs q handoff
  obtain ⟨decoded,_,entry⟩ := Transcript.checked source
  have deep : 0 < a.budget.depth := by
    by_cases pos : 0 < a.budget.depth
    · exact pos
    have shallow : a.budget.depth ≤ 0 := Nat.le_of_not_gt pos
    have zero : (actual a o rs).budget.depth = 0 := Nat.eq_zero_of_le_zero shallow
    simp only [Dispatch.read,EchoLock.decodeExact,decoded,Dispatch.start,zero,ite_true] at handoff
    contradiction
  obtain ⟨meaning,eqs⟩ := cert.2.1
  letI : Meaning := meaning
  cases slot : p.fns[10]? with
  | none => simp [entryShape,slot] at entry
  | some f =>
    obtain ⟨_,params,pre,out,⟨code,body⟩,_⟩ := shape entry slot
    have legal : Static.Admissible p f [] := by constructor <;> simp [params]
    have req : Requires p f [] := by simp [Requires,Within,pre]
    have all := (cert.2.2 meaning eqs).2
    have result : Coverage.Result p (actual a o rs) f (drivers obs a) true (.handoff q) := by
      rw [← handoff]
      obtain ⟨i,as,b,fuel,next,w,input⟩ := a
      change i = 10 at id
      change as = [] at args
      subst i as
      obtain ⟨_,_,_,ok⟩ := (all next 10 f code slot body [] legal req input).1 b deep obs w fuel
      exact ok o rs
    obtain ⟨c,t,opening,_⟩ := result.1
    apply replayed
    intro z path
    exact (progress (a := actual a o rs) (p := p) (rest := drivers obs a) out).mp
      ((exactly opening).mp result.1 z path)

#print axioms sessions
end Schedule
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
