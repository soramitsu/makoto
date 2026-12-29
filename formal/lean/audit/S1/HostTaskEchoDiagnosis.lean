import HostTaskEchoScan

/-! A failed worker search alone is not a clock cut. Require the
    service slot and its live handles, a typed ordinary replay with
    no intervening shared decision, and the actual local clock.
    Keep the original scheduler verdict in the conclusion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}
open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept.Continuous (eng aligned)
open Mutex.Accept.WorkerTurn (Mem)
variable {mem out : Mem} {fuel site tick : Nat}


def workerAt (q : Start) : Bool :=
  match q.aux 1, q.aux 2 with
  | some (.shared (.mutex 1)), some (.shared (.atomic 2)) =>
    q.ctrl.live.fid == 7 && decide (0 < q.ctrl.ticks) &&
    (store q).locals[1]? == some Raw.Full.empty &&
    (store q).locals[2]? == some Raw.Full.empty
  | _,_ => false

def diagnose (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Raw.Config Window × Mem) := do
  guard (workerAt q && (Mutex.Accept.Continuous.locate p b q).isNone)
  let f ← p.fns[7]?
  let (c,m) ← scanLimit p f b (Raw.rank b q.ctrl+1) q.ctrl q.data.host
  guard (c.ticks = b.steps)
  return (c,m)

structure WorkerStop (p : Schema.Program) (b : Raw.Budget) (q : Start)
    (z : Raw.Config Window) (out : Mem) : Prop where
  frame : workerAt q = true
  missed : Mutex.Accept.Continuous.locate p b q = none
  entry : ∃ f n, p.fns[7]? = some f ∧ ToLimit p f b q.ctrl q.data.host n z out
  exactTime : z.ticks = b.steps

theorem workerIff :
    diagnose p b q = some (z,out) ↔ WorkerStop p b q z out := by
  simp only [diagnose,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨frame,missed⟩,f,found,_,_,scan,_,clock,rfl,rfl⟩
    obtain ⟨n,path⟩ := ToLimit.detect scan
    exact ⟨frame,missed,⟨f,n,found,path⟩,clock⟩
  · rintro ⟨frame,missed,⟨f,n,found,path⟩,clock⟩
    exact ⟨(),⟨frame,missed⟩,f,found,z,out,path.recheck (Nat.lt_succ_self _),(),clock,rfl,rfl⟩

theorem WorkerStop.original (checked : WorkerStop p b q z out) (o : Heap.Oracle) :
    Relay.Entry.Socket.action p o b q = .fault .invalid := by
  have frame := checked.frame
  unfold workerAt at frame
  split at frame <;> try contradiction
  rename_i one two
  have pos := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp frame).1).1).2
  have tick := Nat.ne_of_gt (of_decide_eq_true pos)
  simp [Relay.Entry.Socket.action,one,tick,Mutex.Accept.Continuous.Rounds.action,checked.missed]

theorem WorkerStop.actual (checked : WorkerStop p b q z out) :
    spent Raw.machine b z = true ∧
    (Raw.step Raw.machine p b {} z).status = .abort .steps ∧
    ∃ f n, p.fns[7]? = some f ∧
      Live Raw.machine eng p f b n q.ctrl q.data.host z out ∧
      ∀ fuel, n < fuel → drive Raw.machine eng p f b fuel q.ctrl q.data.host =
        .rejected .limit (place Raw.machine z.live.stack) (b.steps + 1) := by
  obtain ⟨f,n,found,path⟩ := checked.entry
  obtain ⟨live,hit⟩ := path.live
  refine ⟨hit,(stepLimit hit p).1,f,n,found,live,?_⟩
  intro fuel ample
  rw [path.reject ample,checked.exactTime]

theorem WorkerStop.source (checked : WorkerStop p b q z out) (prior : Sourced p q.ctrl) :
    Sourced p z := by
  obtain ⟨_,_,_,path⟩ := checked.entry
  exact prior.live path.live.1

#print axioms workerIff
#print axioms WorkerStop.original
#print axioms WorkerStop.actual
#print axioms WorkerStop.source
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
