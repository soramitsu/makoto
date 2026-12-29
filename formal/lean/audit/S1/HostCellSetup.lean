import HostMutexSequence
import HostCellProjection
import HostCellDraws

/-! One allocation oracle drives the ordinary parent prefix and both
    shared wrappers. Shared draws do not consume ordinary stock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Raw.Full
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain}

def positions (o : Heap.Oracle) := if o 0 then [0,1] else [0]

theorem Ready.charges (h : Ready p s) (o : Heap.Oracle) :
    Draws o (HostBox.box s.first.before.data) (HostBox.box (s.lastNode o).data) (positions o) := by
  have start := (actual h.first.read).cursor
  have change := (made h.first.first).frame
  have same : s.first.change.after.data.stock = s.first.before.data.stock :=
    congrArg (fun u => u.data.stock) change
  have first : Draws o (HostBox.box s.first.before.data) (HostBox.box (s.mid o).data) [0] := by
    have cost : (s.mid o).data.next = s.first.before.data.next + 1 := by
      rw [start]; exact (h.first.acceptance o).1
    have draw := Draws.wrapper (o := o) (s := HostBox.box s.first.before.data)
      (t := HostBox.box (s.mid o).data) cost same
    rw [show (HostBox.box s.first.before.data).next = 0 from start] at draw
    exact draw
  cases q : o 0 with
  | false =>
    simp only [Chain.lastNode,positions,q,Bool.false_eq_true,if_false]
    exact first
  | true =>
    have second : Draws o (HostBox.box (s.mid o).data) (HostBox.box (s.sent o).data) [1] := by
      have draw := Draws.wrapper (o := o) (s := HostBox.box (s.mid o).data)
        (t := HostBox.box (s.sent o).data) rfl rfl
      have n : (s.mid o).data.next = 1 := (h.first.acceptance o).1
      rw [show (HostBox.box (s.mid o).data).next = 1 from n] at draw
      exact draw
    simp only [Chain.lastNode,positions,q,if_true]
    split <;> exact first.trans second

def inspect (bs : List UInt8) : Option (Schema.Program × Chain) := do
  let p ← EchoLock.decode bs
  guard (EchoParent.Launch.inspect p).isSome
  let s ← Mutex.join p
  return (p,s)

structure Checked (p : Schema.Program) (s : Chain) : Prop where
  prefixRun : Reached p s.first.before
  prepared : Ready p s
  launch : ∃ f out, EchoParent.Launch.inspect p = some (f,out)
  reaches : ∀ o rest, Tasks.Reachable (combined p o rest) (.running s.firstPool) (terminal s o)
  account : ∀ o, Draws o (HostBox.box s.first.before.data)
    (HostBox.box (s.lastNode o).data) (positions o)
  projected : ∀ o, Separate (s.lastNode o) ∧ EchoShared.build o 0 prior cells.mu cells.atom =
    some ((s.lastNode o).data.next,status o,(s.lastNode o).aux)
  registered : ∀ o : Heap.Oracle, o 0 = true → o 1 = true →
    (s.finished o).tasks.read 1 = some (.live 10 (s.success o)) ∧
    (s.finished o).cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
    (s.finished o).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
    (s.finished o).cells.next = 3 ∧ (s.finished o).tasks.next = 2 ∧ Registry p (s.finished o)

theorem certified {bs : List UInt8} (ok : inspect bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Checked p s := by
  simp only [inspect,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.isSome_iff_exists,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,launch,_,run,rfl,rfl⟩ := ok
  have h := joined run
  exact ⟨Raw.uniqueAt read,actual h.first.read,h,launch,h.run,h.charges,h.agrees,fun o _ _ => contents _ o h⟩

#print axioms certified

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
