import HostCellRelayResponse

/-! Connect the reply from the parent to the checked spawn and
    closure call. The same payload and unread tape enter the service.
    The retry route instead runs the entire ordinary prefix to the
    checked failing instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

open EchoParent
variable {out : Out} {g : Func} {body : EchoStart.Body} {sp : Span}
    {x : Int} {z : Start} {reply : Reply} {log : Constructor.Entry.Transcript.Log}

def Forwarded [Meaning] (p : Schema.Program) (f : Func) (out : Out) (g : Func)
    (body : EchoStart.Body) (u z : Start) (x : Int) : Prop :=
  Issued p f out u z x ∧
    ∃ child worker,
      dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned x 0)
        35 14 captures 7 (echo cells x 0) root.budget z = some (child,worker) ∧
      Result p (cells.cloned x 0) (request cells x 0) 7 (echo cells x 0)
        root.budget z child worker ∧
      Child.Dispatch p g body z root.budget cells x 0 child worker ∧
      worker.data.host.tape = u.data.host.tape

theorem forward [Meaning] (issued : Issued p f out u z x)
    (point : EchoStart.Worker p g body sp) : Forwarded p f out g body u z x := by
  obtain ⟨child,worker,ok,pass,call⟩ :=
    echoDispatch (b := root.budget) issued.received point z (by decide)
  have data : z.data = u.data := (issued.caller none).2.2.1
  exact ⟨issued,child,worker,ok,pass,call,call.stable.2.2.1.trans (by rw [data])⟩

def Changed (rs : Race.Tape) : Reply → Reply
  | .grant socket node => .grant socket (later node rs)
  | .retry err second => .retry err second

def Covered [Meaning] (p : Schema.Program) (f : Func) (out : Out) (g : Func)
    (body : EchoStart.Body) (q u : Start) (xs : List Nat)
    (log : Constructor.Entry.Transcript.Log) (reply : Reply) : Prop :=
  (∀ o, Route p f o xs q u) ∧ Separate u ∧ u.aux = Mutex.Accept.fixed ∧
    u.data.next = 2 ∧ u.data.stock = q.data.stock ∧
    match reply with
    | .grant socket node => First log socket ∧ Forwarded p f out g body u node socket
    | .retry err second => Again log err second ∧ Retry p f q u xs second

theorem covered [Meaning] {tail : Race.Tape}
    (ready : Mutex.Ready p s) (checked : Launch.inspect p = some (f,out))
    (point : EchoStart.Worker p g body sp)
    (routes : ∀ o, Route p f o xs q (later u tail))
    (frame : q.aux = Mutex.Accept.fixed) (next : q.data.next = 2)
    (hit : classify p u log = some reply) :
    Covered p f out g body q (later u tail) xs log (Changed tail reply) := by
  obtain ⟨_,free,slots,cursor,stock⟩ := (routes grant).result
  refine ⟨routes,free,slots.trans frame,cursor.trans next,stock,?_⟩
  cases reply with
  | grant socket node =>
    obtain ⟨logged,accepted,path⟩ := first hit
    exact ⟨logged,forward (issue ready checked (slots.trans frame) free accepted
      (Suffix.copied path tail)) point⟩
  | retry err second =>
    obtain ⟨logged,stop⟩ := again hit
    exact ⟨logged,retried routes stop⟩

theorem replacement [Meaning] (ready : Mutex.Ready p s) (checked : Launch.inspect p = some (f,out))
    (point : EchoStart.Worker p g body sp)
    (ok : scan p f n (later (s.success grant) rs) = some (xs,u,reply)) :
    let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
    agrees rs log ∧ unused rs log = u.data.host.tape ∧ xs.length < n ∧
    ∀ tape, agrees tape log →
      Covered p f out g body (later (s.success grant) tape) (later u (unused tape log))
        xs log (Changed (unused tape log) reply) := by
  intro log
  obtain ⟨free,path,hit⟩ := scanned ok
  obtain ⟨len,did,_⟩ := walked path
  obtain ⟨orig,rest⟩ := Suffix.recorded did
  obtain ⟨next,slots⟩ := ready.first.complete grant s.ctrl s.next s.yes
  refine ⟨orig,rest,len,?_⟩
  intro tape same
  have replay := Suffix.replay did same
  have frame : (later (s.success grant) tape).aux = Mutex.Accept.fixed := slots
  exact covered ready checked point (fun o => traced frame (separate frame free) replay o)
    frame next hit

#print axioms forward
#print axioms covered
#print axioms replacement
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
