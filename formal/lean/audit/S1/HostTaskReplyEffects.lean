import HostTaskReplyInput

/-! The checked close and save are ordinary operations. Neither
    can consult the heap oracle. Recover the two bodyless declarations
    from the host and counter checks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}

def saved (a : Mem) (x : Int) := update (closed a x) 41 (answer a x)

theorem firstGuard {α : Type} {flag : Bool} {k : Unit → Option α} {r : α}
    (h : (guard flag >>= k) = some r) : flag = true := by
  cases flag <;> first | rfl | contradiction

theorem fromLocations {sites : EchoCounter.Site → Stmt}
    (hit : EchoCounter.locations p = some sites) :
    ∃ g, p.fns[21]? = some g ∧ g.body = none := by
  have guarded := firstGuard (flag := (p.fns[21]?).any (EchoCounter.decl true) &&
    (p.fns[22]?).any (EchoCounter.decl false)) (k := _) hit
  obtain ⟨g,idx,leaf⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp guarded).1
  unfold EchoCounter.decl at leaf
  have w := (Bool.and_eq_true_iff.mp leaf).1
  have v := (Bool.and_eq_true_iff.mp w).1
  have u := (Bool.and_eq_true_iff.mp v).1
  exact ⟨g,idx,Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp u).2⟩

theorem addLeaf (ok : EchoCounter.accepts p = true) :
    ∃ g, p.fns[21]? = some g ∧ g.body = none := by
  obtain ⟨_,hit,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  exact fromLocations hit

theorem plain (hit : Machine.check p a.host.calls close = some (f,socket x)) :
    HostReserve.marked p close = false ∧ HostBox.marked p close = false := by
  have mark := (Machine.called hit).1
  simp only [close,Machine.marked] at mark
  split at mark <;> try contradiction
  rename_i tag
  simp [close,HostReserve.marked,HostBox.marked,tag]

theorem effects (h : Prepared p f v x) :
    Machine.perform p v.data.host close = .ok {data := (closed v.data x).host} ∧
    Calls.shape p (closed v.data x).host.calls = true ∧
    Machine.perform p (closed v.data x).host save = .ok {data := (saved v.data x).host} ∧
    Calls.shape p (saved v.data x).host.calls = true ∧
    ∃ g, p.fns[28]? = some g ∧ g.body = none := by
  obtain ⟨did,typed,status,fits,decl⟩ := closing h.call h.shape
  have blank : (store v).tickets = [] := by
    have free := h.free
    simp only [Cycle.vacantWord,Bool.and_eq_true,List.isEmpty_iff] at free
    exact free.1.2
  have room : writable (closed v.data x).host.calls.live.store = true := by
    simp [closed,update,Machine.put,HostLive.write,writable]
    exact h.room
  obtain ⟨wrote,shape⟩ := saving (a := closed v.data x) (t := answer v.data x)
    (Machine.checked h.call).1 h.views typed status fits h.signed room blank
  exact ⟨did,typed,wrote,shape,decl⟩

#print axioms firstGuard
#print axioms fromLocations
#print axioms addLeaf
#print axioms plain
#print axioms effects
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
