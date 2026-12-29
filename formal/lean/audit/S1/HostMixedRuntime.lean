import HostMixedCertificate

/-! Erase the vacuous return contracts from every remaining parent
    request. Keep ordinary errors, post-handoff progress, all faults,
    and the request's actual scheduler and allocation oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {obs : Machine.Obs} {a : HostReserve.VC.Input} {o : Heap.Oracle}
    {rs : Machine.Tape obs} {M : Meaning}

def Runtime (p : Schema.Program) (req : HostBox.Request obs)
    (rest : Driver obs) : Dispatch.Result obs → Prop
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff q =>
    let m := machine p req.budget req.oracle rest
    After m (Tasks.initial req.fid q) (JobSafe m)

theorem dispatch (dec : Raw.decodeAll bs = some p) (ready : check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (active : Awake a)
    (rest : Driver obs) :
    let req := actual a o rs
    let result := Dispatch.read bs req
    @Coverage.Result obs M p req f rest true result ↔ Runtime p req rest result := by
  letI : Meaning := M
  obtain ⟨id,args,deep,_,_⟩ := active
  obtain ⟨g,t,h⟩ := inspected ready slot
  obtain ⟨i,span,tail,body⟩ := h.initial
  have start : Initial p a f (cursor i span tail) t := by
    refine ⟨Nat.lt_trans Nat.zero_lt_one deep,id.symm ▸ slot,?_,?_⟩
    · simp [Raw.beginAt,id,slot,body,cursor]
    · rw [args,h.ready]
  dsimp only
  cases event : Dispatch.read bs (actual a o rs) with
  | ordinary answer =>
    cases answer with
    | success answer =>
      exact ⟨fun _ => trivial,fun _ => ⟨⟨restored start dec event,promised out _ _ _⟩,by simp⟩⟩
    | rejected why site count => exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩
  | handoff q =>
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at event
    obtain ⟨fn,c,u,opened⟩ := Dispatch.handoff.mp event
    cases Option.some.inj (opened.function.symm.trans start.slot)
    constructor
    · intro good z path
      exact (progress (a := actual a o rs) (p := p) (rest := rest) out).mp
        ((exactly opened).mp good.1 z path)
    · intro good
      refine ⟨(exactly opened).mpr ?_,by simp⟩
      intro z path
      exact (progress (a := actual a o rs) (p := p) (rest := rest) out).mpr (good z path)

def Outstanding (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ a, Awake a → ∀ obs rs, ¬ Reviewed obs a rs → ∀ o,
    let req := actual a o rs
    Runtime p req (drivers obs a) (Dispatch.read bs req)

theorem remainingRuntime (ok : echo bs = some p) (ready : check p = true) :
    Others bs p drivers ↔ Outstanding bs p drivers := by
  obtain ⟨dec,seen,entry⟩ := checked ok
  constructor
  · intro all a active obs rs other o
    obtain ⟨_,_,_,⟨m,eqs⟩,_⟩ := Package.Echo.inspected seen
    cases slot : p.fns[10]? with
    | none => simp [entryShape,slot] at entry
    | some f =>
      obtain ⟨_,_,_,out,_⟩ := shape entry slot
      exact (dispatch (M := m) dec ready slot out active (drivers obs a)).mp
        (all m eqs f slot a active obs rs other o)
  · intro all m eqs f slot a active obs rs other o
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    exact (dispatch dec ready slot out active (drivers obs a)).mpr (all a active obs rs other o)

theorem characterized {chain : Mutex.Chain} {rest : Mutex.Machine}
    (ok : echo bs = some p) (ready : check p = true)
    (seen : Entry.inspect bs = some (p,chain))
    (same : drivers emptyObs root = Constructor.Echo.choices p rest) :
    Certified bs p drivers ↔ PendingJobs p chain rest ∧ Outstanding bs p drivers := by
  rw [certificate ok ready seen same,remainingRuntime ok ready]

#print axioms dispatch
#print axioms remainingRuntime
#print axioms characterized
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
