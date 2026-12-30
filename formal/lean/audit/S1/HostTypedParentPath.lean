import HostTypedFollow

/-! Parent steps are split between ordinary Core evaluation and
    listener-specific operations. Track ordinary owners and unused
    allocation identities separately through both kinds of step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ListenerFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}

def Shape (p : Schema.Program) (q : Start) := Calls.shape p q.data.host.calls = true

structure Same (p : Schema.Program) (q u : Start) : Prop where
  stock : u.data.stock = q.data.stock
  books : (Calls.engine.books u.data.host.calls).Perm (Calls.engine.books q.data.host.calls)
  typed : Shape p q → Shape p u

theorem retained (state : u.data.host.calls = q.data.host.calls)
    (stock : u.data.stock = q.data.stock) : Same p q u :=
  ⟨stock,by rw [state],fun h => by unfold Shape; rw [state]; exact h⟩

theorem same (data : u.data = q.data) : Same p q u :=
  retained (by rw [data]) (by rw [data])

theorem Same.trans (first : Same p q u) (second : Same p u v) : Same p q v :=
  ⟨second.stock.trans first.stock,second.books.trans first.books,second.typed ∘ first.typed⟩

theorem regular {x y : Config} {a d : HostBox.Memory emptyObs}
    (run : Raw.Full.Live Raw.machine (HostReserve.engine emptyObs o) p f b n x a y d) :
    ((HostReserve.engine emptyObs o).books d).Perm ((HostReserve.engine emptyObs o).books a) ∧
      (Calls.shape p a.host.calls = true → Calls.shape p d.host.calls = true) := by
  induction run with
  | here => exact ⟨.refl _,id⟩
  | more go _ ih =>
    have perm := balanced (Raw.Full.keeps (HostReserve.lawful emptyObs o) go.1)
    rw [go.2.2.2] at perm
    exact ⟨ih.1.trans perm,fun _ => ih.2 go.2.1⟩

theorem segment (run : Raw.Full.Live Raw.machine (HostReserve.engine emptyObs o)
    p f b n q.ctrl q.data u.ctrl u.data) (stock : u.data.stock = q.data.stock) :
    Same p q u := by
  obtain ⟨perm,shape⟩ := regular run
  rw [HostReserve.books,HostReserve.books,stock] at perm
  refine ⟨stock,?_,shape⟩
  apply List.perm_iff_count.mpr
  intro x
  have counts := List.perm_iff_count.mp perm x
  simp only [List.count_append] at counts
  exact Nat.add_right_cancel counts

theorem path (hit : runPathAt b p f xs q = some u) : Same p q u := by
  induction xs generalizing q with
  | nil =>
    cases hit
    exact same rfl
  | cons i xs ih =>
    rw [runPathAt] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i d effect
    simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      beq_iff_eq,Option.isNone_iff_eq_none] at hit
    obtain ⟨_,⟨⟨shape,go⟩,result⟩,_,⟨_,stock⟩,tail⟩ := hit
    refine Same.trans ?_ (ih tail)
    exact segment (o := grant) (f := f) (b := b) (n := 1)
      (.more (d := d) ⟨effect,shape,go,result⟩ (.here ..)) stock

theorem moved (ok : Again.Moved b p xs q u) : Same p q u := by
  obtain ⟨_,_,run⟩ := ok.actual
  exact segment (run grant) ok.stock

#print axioms retained
#print axioms same
#print axioms Same.trans
#print axioms regular
#print axioms segment
#print axioms path
#print axioms moved
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
