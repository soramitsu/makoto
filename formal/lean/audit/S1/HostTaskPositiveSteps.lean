import HostTaskPositiveSetup

/-! Silence excludes host requests at each ordinary instruction.
    The resulting path preserves every host and allocator component
    other than the live Core data. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}

variable {m : HostBox.Memory emptyObs} {d : HostBox.Change emptyObs}
    {stack : Raw.Spine Raw.Window}

private theorem silent (off : HostReserve.VC.atTop Raw.machine (Machine.marked p) stack = false)
    (ok : effectAt Raw.machine (generic grant) p f m stack = .ok d) :
    d.data.host.world = m.host.world ∧ d.data.host.tape = m.host.tape := by
  cases stack with
  | nil => contradiction
  | cons a tail =>
    cases a with
    | block w =>
      simp only [effectAt,HostReserve.VC.atTop] at ok off
      split at ok
      · rename_i stmt next hit
        rw [hit] at off
        change Machine.marked p stmt.kind = false at off
        change HostReserve.perform grant p m stmt.kind = .ok d at ok
        unfold HostReserve.perform at ok
        split at ok
        · split at ok <;> cases ok
          exact ⟨rfl,rfl⟩
        unfold HostBox.perform at ok
        split at ok
        · split at ok <;> cases ok
          exact ⟨rfl,rfl⟩
        simp only [Machine.perform,off,Bool.false_eq_true,ite_false,Machine.ordinary] at ok
        split at ok <;> cases ok
        exact ⟨rfl,rfl⟩
      · cases ok; exact ⟨rfl,rfl⟩
    | loop l ph first =>
      cases ph with
      | head =>
        simp only [effectAt,generic,HostReserve.engine,HostBox.engine,Machine.engine,
          Machine.ordinary] at ok
        split at ok <;> cases ok
        exact ⟨rfl,rfl⟩
      | top | body => cases ok; exact ⟨rfl,rfl⟩

structure Kept (q u : Start) : Prop where
  world : u.data.host.world = q.data.host.world
  tape : u.data.host.tape = q.data.host.tape
  cursor : u.data.next = q.data.next
  stock : u.data.stock = q.data.stock
  rights : u.aux = q.aux

theorem Kept.trans (h : Kept q v) (g : Kept v u) : Kept q u :=
  ⟨g.world.trans h.world,g.tape.trans h.tape,g.cursor.trans h.cursor,g.stock.trans h.stock,
    g.rights.trans h.rights⟩

theorem walked (run : steps b p f xs q = some u) :
    runPathAt b p f xs q = some u ∧ Kept q u := by
  induction xs generalizing q with
  | nil => cases run; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons i xs ih =>
    rw [steps] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.not_eq_true'] at run
    obtain ⟨_,off,v,step,rest⟩ := run
    obtain ⟨tail,endKept⟩ := ih rest
    rw [runPathAt] at step ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step ⊢
    obtain ⟨a,pre,step⟩ := step
    refine ⟨⟨a,pre,?_⟩,?_⟩
    · split at step <;> try contradiction
      simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq] at step ⊢
      obtain ⟨t,go,w,clear,rfl⟩ := step
      exact ⟨t,go,w,clear,tail⟩
    · split at step <;> try contradiction
      rename_i d hit
      obtain ⟨world,tape⟩ := silent off hit
      simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq,
        Bool.and_eq_true,beq_iff_eq] at step
      obtain ⟨_,_,_,⟨⟨_,cursor⟩,stock⟩,rfl⟩ := step
      refine Kept.trans ?_ endKept
      exact ⟨world,tape,cursor,stock,rfl⟩

#print axioms Kept.trans
#print axioms walked

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
