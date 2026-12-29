import HostCellRelaySocketService

/-! Start with the inspected package and constructor publication.
    For any matching successful accept, obtain the selected service
    state with the original ownership and remaining tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule
open Owners (pair forkedTable baseTable)
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State}
open Constructor.Entry
variable {body : EchoStart.Body} {sp : Span} {x : Int} {decl : Out}
    {bs : List UInt8} {report : Transcript.Report emptyObs}
    {c : Raw.Config Raw.Window} {store : Store} {replies : Race.Tape}

def Started [Meaning] (p : Schema.Program) (s : Mutex.Chain) (report : Transcript.Report emptyObs)
    (f : Func) (c : Raw.Config Raw.Window) (store : Store) (decl : Out)
    (g : Func) (body : EchoStart.Body) (rs : Race.Tape) (xs : List Nat)
    (u z : Start) (x : Int) (replies : Race.Tape) (o : Heap.Oracle) (name : Nat → Nat) :=
  let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
  let tail := Suffix.left report log replies
  ∀ m tape, ∃ r q child worker,
    Joined.Fixed (Origin.flow p f o m tape) 38 (Origin.initial f c store o replies) (Origin.pool r) ∧
    Choices.Solo r q ∧ r.cells = (s.finished o).cells ∧ r.tasks.next = 2 ∧
    Covered p f decl g body q (later u tail) xs log (.grant x (later z tail)) ∧
    Relay.dispatch p f 4 (EchoParent.Launch.versions f) (EchoParent.Launch.input f)
      (cells.cloned x 0) 35 14 EchoParent.captures 7 (echo cells x 0)
      root.budget (later z tail) = some (child,worker) ∧
    Child.Dispatch p g body (later z tail) root.budget cells x 0 child worker ∧
    worker.data.host.tape = tail ∧ Service p g name r (later u tail) (later z tail) child worker

theorem started [Meaning] (ready : Mutex.Ready p s) (point : EchoStart.Worker p g body sp)
    (different : name 1 ≠ name 2) (both : (o 0 && o 1) = true)
    (hit : Reached p s report f c store decl g body rs xs u (.grant x z) replies o) :
    Started p s report f c store decl g body rs xs u z x replies o name := by
  simp only [Reached,both,ite_true,Changed] at hit
  intro m tape
  obtain ⟨a,q,path,solo,same,size,covered⟩ := hit m tape
  obtain ⟨child,worker,send,call,unused,service⟩ :=
    service ready point different solo same size covered
  exact ⟨a,q,child,worker,path,solo,same,size,covered,send,call,unused,service⟩

theorem workersFromBytes (inspected : Transcript.inspected bs = some (p,s,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t decl g body sp, @Joined.Execution model p s f c t ∧
        EchoParent.Launch.inspect p = some (f,decl) ∧ EchoStart.Worker p g body sp ∧
        ∀ rs xs u x z, decidePath p f (later (s.success grant) rs) = some (xs,u,.grant x z) →
          let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
          (∀ tail, ∃ replies, Suffix.matching report log replies ∧
            Suffix.left report log replies = tail) ∧
          ∀ replies, Suffix.matching report log replies → ∀ o : Heap.Oracle,
            (o 0 && o 1) = true → ∀ name : Nat → Nat, name 1 ≠ name 2 →
            @Started model p s report f c t decl g body rs xs u z x replies o name := by
  obtain ⟨unique,release,model,all⟩ := boundedFromBytes inspected
  obtain ⟨entry,_⟩ := Transcript.inspectSound inspected
  simp only [Constructor.Entry.qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨_,_,accepted,_,_,rfl,rfl⟩,_,_,rfl,rfl⟩ := entry
  have ready := Mutex.joined (Joined.assembled (Joined.extract accepted).1)
  refine ⟨unique,release,model,?_⟩
  intro meaning law
  letI : Meaning := meaning
  obtain ⟨ordinary,f,c,t,decl,g,body,sp,execution,checked,point,run⟩ := all meaning law
  refine ⟨ordinary,f,c,t,decl,g,body,sp,execution,checked,point,?_⟩
  intro rs xs u x z ok log
  obtain ⟨supply,seen⟩ := (run rs).2 xs u (.grant x z) ok
  refine ⟨supply,?_⟩
  intro replies matching o both name different
  exact started ready point different both ((seen replies matching).2.2 o)

#print axioms started
#print axioms workersFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
