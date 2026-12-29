import HostCellRelaySocketChoices

/-! Run the checked choice table from the sole published parent
    after its ordinary accept path. Keep its original task table
    and unread suffix through the call into the service. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule EchoParent
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State} {body : EchoStart.Body} {sp : Span} {x : Int}
    {decl : Out} {log : Constructor.Entry.Transcript.Log}
open Constructor.Entry
variable {deny accept : Post.Config} {bs : List UInt8} {report : Transcript.Report emptyObs}
    {c : Raw.Config Raw.Window} {st : Store} {replies : Race.Tape}

def Orders [Meaning] (p : Schema.Program) (s : Mutex.Chain) (report : Transcript.Report emptyObs)
    (f : Func) (c : Raw.Config Raw.Window) (st : Store) (decl : Out)
    (g : Func) (body : EchoStart.Body) (rs : Race.Tape) (xs : List Nat)
    (u z : Start) (x : Int) (replies : Race.Tape) (o : Heap.Oracle) (name : Nat → Nat)
    (deny accept : Post.Config) :=
  let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
  let tail := Suffix.left report log replies
  ∀ m tape, ∃ r q child worker,
    Joined.Fixed (Origin.flow p f o m tape) 38 (Origin.initial f c st o replies) (Origin.pool r) ∧
    Choices.Solo r q ∧ r.cells = (s.finished o).cells ∧ r.tasks.next = 2 ∧
    Covered p f decl g body q (later u tail) xs log (.grant x (later z tail)) ∧
    Child.Dispatch p g body (later z tail) root.budget cells x 0 child worker ∧
    worker.data.host.tape = tail ∧ Service p g name r (later u tail) (later z tail) child worker ∧
    ∀ b, Choices.Exhaustive (system p o b) (r.resume 1 10 (later u tail)) (later z tail)
      child worker deny accept (Continuous.Rounds.action p b)

theorem orders [Meaning] (point : EchoStart.Worker p g body sp)
    (ok : decidePath p f (later (s.success grant) rs) = some (xs,u,.grant x z))
    (valid : branches p z = some (deny,accept)) (both : (o 0 && o 1) = true)
    (start : Started p s report f c st decl g body rs xs u z x replies o name) :
    Orders p s report f c st decl g body rs xs u z x replies o name deny accept := by
  obtain ⟨_,ac,path⟩ := first (scanned ok).2.2
  intro m tape
  obtain ⟨r,q,child,w,pub,solo,same,size,done,send,d,unused,service⟩ := start m tape
  refine ⟨r,q,child,w,pub,solo,same,size,done,d,unused,service,?_⟩
  intro b
  obtain ⟨_,free,frame,cursor,_,_,issued,_⟩ := done
  let tail := Suffix.left report (Suffix.seen root.budget p f xs (later (s.success grant) rs)) replies
  have state : Parent p (later u tail) (later z tail) x :=
    ⟨frame,free,cursor,ac,Suffix.copied path tail,(branchData valid).1⟩
  exact choices point both (solo.resume _) size state ((recheck p z tail).trans valid)
    issued send d b

theorem ordersFromBytes (inspected : Transcript.inspected bs = some (p,s,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t decl g body sp, @Joined.Execution model p s f c t ∧
        Launch.inspect p = some (f,decl) ∧ EchoStart.Worker p g body sp ∧
        ∀ rs xs u x z, decidePath p f (later (s.success grant) rs) = some (xs,u,.grant x z) →
          ∀ deny accept, branches p z = some (deny,accept) →
          let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
          (∀ tail, ∃ replies, Suffix.matching report log replies ∧
            Suffix.left report log replies = tail) ∧
          ∀ replies, Suffix.matching report log replies → ∀ o : Heap.Oracle,
            (o 0 && o 1) = true → ∀ name : Nat → Nat, name 1 ≠ name 2 →
            @Orders model p s report f c t decl g body rs xs u z x replies o name deny accept := by
  obtain ⟨unique,release,model,all⟩ := workersFromBytes inspected
  refine ⟨unique,release,model,?_⟩
  intro meaning law
  letI : Meaning := meaning
  obtain ⟨ordinary,f,c,t,decl,g,body,sp,execution,checked,point,run⟩ := all meaning law
  refine ⟨ordinary,f,c,t,decl,g,body,sp,execution,checked,point,?_⟩
  intro rs xs u x z ok deny accept valid log
  obtain ⟨supply,seen⟩ := run rs xs u x z ok
  refine ⟨supply,?_⟩
  intro replies matching o both name different
  exact orders point ok valid both (seen replies matching o both name different)

#print axioms orders
#print axioms ordersFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
