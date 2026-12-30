import HostTaskEchoRelease

/-! Ordinary execution from a detached or failed launch. The
    interpreter sees the original store, world and tape. The
    auxiliary frame, private heap cursor and stock are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

theorem frameIrrelevant (ok : runPathAt b p f ops q = some u) (frame : S1.Frame) :
    u.aux = q.aux ∧ runPathAt b p f ops {q with aux := frame} = some {u with aux := frame} := by
  induction ops generalizing q with
  | nil =>
    simp only [runPathAt,Option.some.injEq] at ok
    exact ⟨congrArg (·.aux) ok.symm,by rw [ok];rfl⟩
  | cons i rest ih =>
    rw [runPathAt] at ok ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok ⊢
    obtain ⟨a,ready,ok⟩ := ok
    refine ⟨?_,a,ready,?_⟩
    · split at ok <;> try contradiction
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,tail⟩ := ok
      exact (ih tail).1
    · split at ok <;> try contradiction
      simp only [Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨a,one,c,two,tail⟩ := ok
      exact ⟨a,one,c,two,(ih tail).2⟩

def ordinary (b : Raw.Budget) (p : Schema.Program) (ops : List Nat) (q : Start) : Option Start := do
  let f ← p.fns[10]?
  guard (vacant q.data && q.ctrl.live.fid == 10 && q.data.host.calls.live.fid == 10)
  let u ← runPathAt b p f ops q
  guard (vacant u.data && (store u).locals[38]? == some Raw.Full.empty)
  return u

structure Moved (b : Raw.Budget) (p : Schema.Program) (ops : List Nat) (q u : Start) : Prop where
  actual : ∃ f, p.fns[10]? = some f ∧ ∀ o,
    Live Raw.machine (generic o) p f b ops.length q.ctrl q.data u.ctrl u.data
  same : u.aux = q.aux
  cursor : u.data.next = q.data.next
  stock : u.data.stock = q.data.stock
  clear : vacant u.data = true
  errorSlot : (store u).locals[38]? = some Raw.Full.empty

theorem moved (ok : ordinary b p ops q = some u) : Moved b p ops q u := by
  simp only [ordinary,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨f,slot,_,⟨⟨vacantAt,_⟩,_⟩,_,ran,_,⟨clear,available⟩,rfl⟩ := ok
  obtain ⟨same,run⟩ := frameIrrelevant ran Mutex.Accept.fixed
  have route := Mutex.Accept.tracedAt (q := {q with aux := Mutex.Accept.fixed}) rfl (Mutex.Accept.separate rfl vacantAt) run
  obtain ⟨_,_,_,cursor,stock⟩ := (route grant).result
  exact ⟨⟨f,slot,fun o => (route o).result.1⟩,same,cursor,stock,clear,available⟩

theorem Moved.separated (h : Moved b p ops q u) (frame : q.aux = (Post.released j).slots) :
    Separate u := by
  have aux := h.same.trans frame
  cases j with
  | some i => exact Mutex.Accept.separate aux h.clear
  | none =>
    have other : Separate {u with aux := Mutex.Accept.fixed} :=
      Mutex.Accept.separate rfl h.clear
    intro i atSlot
    by_cases eq : i = 38
    · subst i; exact h.errorSlot
    rw [aux] at atSlot
    change (setSlot Mutex.Accept.fixed 38 (some (.record 3 [])) i).isSome = true at atSlot
    rw [slot_frame _ _ eq] at atSlot
    exact other i atSlot

theorem Moved.passage (path : Moved b p ops q u) (nonempty : ops ≠ []) :
    Passage p b q.ctrl u.ctrl := by
  obtain ⟨_,_,ran⟩ := path.actual
  have live := ran grant
  cases ops with
  | nil => contradiction
  | cons i xs =>
    generalize hx : xs.length = n
    change Live _ _ _ _ _ (xs.length+1) _ _ _ _ at live
    rw [hx] at live
    suffices ∀ {c z m v f}, Live Raw.machine (generic grant) p f b (n+1) c m z v →
        Passage p b c z from this live
    clear live hx
    induction n with
    | zero =>
      intro c z m v f proof
      cases proof with
      | more step tail =>
        cases tail
        exact .one (by rw [step.2.2.1];rfl)
    | succ n ih =>
      intro c z m v f proof
      cases proof with
      | more step tail => exact .join (.one (by rw [step.2.2.1];rfl)) (ih tail)

#print axioms frameIrrelevant
#print axioms moved
#print axioms Moved.separated
#print axioms Moved.passage
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
