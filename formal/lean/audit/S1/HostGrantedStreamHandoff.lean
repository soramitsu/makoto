import HostGrantedBirthEnd

/-! Extract progress at every handoff of the certified service.
    This uses the actual entry slot, arbitrary observation and input tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated


variable {xf yf prelude : Bytes} {xs ys : List Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}


open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (inputsAt)

theorem handoffProgress {obs : Machine.Obs} {tape : Machine.Tape obs}
    {ds : Drivers} {a : HostReserve.VC.Input} {v : Node obs}
    (source : Transcript.echo bs = some p)
    (valid : Transcript.Certified bs p ds) (awake : a.fid = 10 ∧ a.args = [] ∧ 0 < a.budget.depth)
    (hit : Dispatch.read bs (actual a o tape) = .handoff v) :
    let m := Constructor.machine p a.budget o (ds obs a)
    ∀ z, Tasks.Reachable m (Tasks.initial a.fid v) z → JobSafe m z := by
  obtain ⟨dec,_,entry⟩ := Transcript.checked source
  obtain ⟨model,laws⟩ := valid.2.1
  letI : Meaning := model
  have saved := hit
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at saved
  obtain ⟨f,c,u,opened⟩ := Dispatch.handoff.mp saved
  have slot : p.fns[10]? = some f := by rw [← awake.1]; exact opened.function
  obtain ⟨_,params,pre,none,⟨body,code⟩,_⟩ := Transcript.shape entry slot
  have legal : Static.Admissible p f [] := by constructor <;> simp [params]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  have ready := (valid.2.2 model laws).2 a.next
  obtain ⟨_,_,_,result⟩ := (ready 10 f body slot code [] legal req a.input).1
    a.budget awake.2.2 obs a.world a.fuel
  have run : Coverage.Result p (actual a o tape) f (ds obs a) true (Dispatch.read bs (actual a o tape)) := by
    obtain ⟨i,args,b,fuel,next,world,input⟩ := a
    obtain ⟨rfl,rfl,_⟩ := awake
    exact result o tape
  rw [hit] at run
  intro m z path
  exact (Transcript.Startup.progress (a := actual a o tape) (p := p) (rest := ds obs a) none).mp
    ((Transcript.Startup.exactly opened).mp run.1 z path)

#print axioms handoffProgress
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
