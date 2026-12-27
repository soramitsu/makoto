import HostRangeReady
import DataStaticFlow
import HostTicketClear

/-! Replay straight-line code before a call. The static and concrete
    traversals are separate. Static success permits a language fault
    during a cast or a bounds check. Only a successful traversal reaches
    the call. Ticket types survive the entire fragment and rule out
    a ticket destination conflict at the status slot. -/
namespace Makoto.S1.HostLive.RangeReady
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

def preceding (p : Schema.Program) (f : Func) : Static.St → List Stmt → Option Static.St
  | st,[] => some st
  | st,x::xs => do preceding p f (← Static.atomic p f st x.kind) xs

def execute (f : Func) : Store → List Stmt → X Store
  | s,[] => .ok s
  | s,x::xs => do execute f (← Full.perform f s x.kind).data xs

variable {p : Schema.Program} {f : Func} {st u : Static.St} {s : Store}
  {k : StmtKind} {code : List Stmt}

theorem modeled (model : Static.Models p f st s) (ok : preceding p f st code = some u) :
    Static.Safe (execute f s code) (Static.Models p f u) := by
  induction code generalizing st s with
  | nil =>
    cases ok
    exact model
  | cons x xs ih =>
    simp only [preceding,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,head,tail⟩ := ok
    rw [execute]
    exact Static.Safe.bind (Static.atomicOk model head) fun _ after => ih after.2.2 tail

theorem ticketsAfter {t : Store} (types : TicketTypes f s)
    (ok : preceding p f st code = some u) (ran : execute f s code = .ok t) :
    TicketTypes f t := by
  induction code generalizing st s with
  | nil =>
    cases ran
    exact types
  | cons x xs ih =>
    simp only [preceding,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,head,tail⟩ := ok
    cases live : Full.perform f s x.kind with
    | error e => simp only [execute,live,bind,Except.bind,reduceCtorEq] at ran
    | ok d =>
      simp only [execute,live,bind,Except.bind] at ran
      exact ih (types.atomic head live) tail ran

theorem ticketSafeOfTypes (ok : check p f u k = true) (types : TicketTypes f s) :
    ticketSafe k s = true := by
  unfold check at ok
  split at ok <;> try contradiction
  simp only [Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,⟨⟨⟨_,_⟩,dest⟩,_⟩,_⟩ := ok
  exact clearOfTypes (st := u) types dest (fun _ h => by contradiction)

theorem afterChecks (shape : Static.Closed p f) (model : Static.Models p f st s)
    (types : TicketTypes f s) (ok : preceding p f st code = some u) (call : check p f u k = true)
    (obs : Host.Observe Inputs) (w : Effects.World) :
    Static.Safe (execute f s code) fun t =>
      Static.Models p f u t ∧ typed p f t = true ∧ TicketTypes f t ∧ ticketSafe k t = true ∧
      (∃ a, prepare p f t k = some a ∧ a.slot = none ∧ a.old = []) ∧
      ∃ r out world, HostLive.step p f k obs t w r = some (out,world) := by
  have m := modeled model ok
  cases run : execute f s code with
  | error e => rw [run] at m; exact m
  | ok t =>
    rw [run] at m
    have good := Static.shaped shape m
    have current := ticketsAfter types ok run
    have tickets := ticketSafeOfTypes call current
    obtain ⟨a,prepared,rest⟩ := prepareOfCheck call m good tickets
    exact ⟨m,good,current,tickets,⟨a,prepared,rest⟩,HostLive.progress prepared obs w⟩

#print axioms modeled
#print axioms ticketsAfter
#print axioms ticketSafeOfTypes
#print axioms afterChecks
end Makoto.S1.HostLive.RangeReady
