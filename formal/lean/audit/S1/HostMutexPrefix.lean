import HostMutexRun
import HostEchoFailure

/-! Recover the exact control and memory just before the unsupported
    synchronization call. No allocation decision has been consulted, so
    every heap oracle takes the same path to this instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

abbrev Start := Node emptyObs

def independent (p : Schema.Program) : Raw.Spine Raw.Window → Bool
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | none => true
    | some (stmt,_) => !HostReserve.marked p stmt.kind && !HostBox.marked p stmt.kind
  | _ => true

abbrev generic (o : Heap.Oracle) := HostReserve.engine emptyObs o

def seek (p : Schema.Program) (f : Func) : Nat → Raw.Config Raw.Window → Memory → Option Start
  | 0,_,_ => none
  | n+1,c,s => do
    guard (independent p c.live.stack && !spent Raw.machine root.budget c)
    match effectAt Raw.machine (generic grant) p f s c.live.stack with
    | .error .invalid =>
      guard (atMutex c s)
      return ⟨c,s,fun _ => none⟩
    | .error _ => none
    | .ok d =>
      let e := Raw.step Raw.machine p root.budget d.advice c
      guard ((generic grant).shape p f d.data && decide (e.status = .running) && d.result.isNone)
      seek p f n e.state d.data

def locate (p : Schema.Program) : Option Start := do
  let f ← p.fns[10]?
  let c ← Raw.beginAt Raw.machine p 10
  let t ← Calls.prepare p f []
  let q ← seek p f 64 c (HostBox.start HostReserve.VC.Package.Echo.Parent.request f t)
  guard (q.data.next == 0 && (store q).locals[7]? == some (EchoLock.stats 0 0))
  return q

variable {p : Schema.Program} {f : Func} {n : Nat} {c : Raw.Config Raw.Window}
  {s : Memory} {q : Start} {k : Raw.Spine Raw.Window}

private theorem unchanged (ok : independent p k = true) (o : Heap.Oracle) :
    effectAt Raw.machine (generic o) p f s k =
      effectAt Raw.machine (generic grant) p f s k := by
  cases k with
  | nil => rfl
  | cons a tail =>
    cases a with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      simp only [independent,effectAt] at ok ⊢
      cases eq : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,rest⟩ := pair
        rw [eq] at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
        simp only [generic,HostReserve.engine,HostReserve.perform,ok.1,Bool.false_eq_true,
          ite_false,HostBox.perform,ok.2]

structure Stop (p : Schema.Program) (o : Heap.Oracle) (f : Func) (n : Nat)
    (c : Raw.Config Raw.Window) (s : Memory) (q : Start) : Prop where
  trace : ∃ k, k < n ∧ Live Raw.machine (generic o) p f root.budget k c s q.ctrl q.data
  site : atMutex q.ctrl q.data = true
  room : spent Raw.machine root.budget q.ctrl = false
  fault : effectAt Raw.machine (generic o) p f q.data q.ctrl.live.stack = .error .invalid
  blank : q.aux = fun _ => none
  replay : drive Raw.machine (generic o) p f root.budget n c s =
    .rejected .invalid (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks + 1)

theorem sought (ok : seek p f n c s = some q) (o : Heap.Oracle) : Stop p o f n c s q := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨_,⟨plain,room⟩,ok⟩ := ok
    have same := unchanged (s := s) (f := f) plain o
    split at ok <;> try contradiction
    · rename_i fail
      simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,hit,rfl⟩ := ok
      refine ⟨⟨0,Nat.zero_lt_succ _,.here _ _⟩,hit,room,same.trans fail,rfl,?_⟩
      rw [drive,if_neg (by simp [room]),same,fail]
    · rename_i d did
      simp only [Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
        Option.isNone_iff_eq_none] at ok
      obtain ⟨_,⟨⟨shape,go⟩,value⟩,later⟩ := ok
      have past := ih later
      obtain ⟨k,small,trace⟩ := past.trace
      have shaped : (generic o).shape p f d.data = true := shape
      refine ⟨⟨k+1,Nat.succ_lt_succ small,.more ⟨same.trans did,shaped,go,value⟩ trace⟩,
        past.site,past.room,past.fault,past.blank,?_⟩
      simp only [drive,room,Bool.false_eq_true,ite_false,same,did,shaped,ite_true,go,value,past.replay]
      rfl

structure Reached (p : Schema.Program) (q : Start) : Prop where
  state : ∃ f c t, p.fns[10]? = some f ∧ Raw.beginAt Raw.machine p 10 = some c ∧
    Calls.prepare p f [] = some t ∧ ∀ o, Stop p o f 64 c (HostBox.start HostReserve.VC.Package.Echo.Parent.request f t) q
  cursor : q.data.next = 0
  initialized : (store q).locals[7]? = some (EchoLock.stats 0 0)
  separate : Separate q
  failed : ∀ o, HostReserve.enter p {HostReserve.VC.Package.Echo.Parent.request with oracle := o} =
    .rejected .invalid (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks + 1)

theorem actual (ok : locate p = some q) : Reached p q := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,fn,c,start,t,prepare,_,path,_,⟨cursor,slot⟩,rfl⟩ := ok
  refine ⟨⟨f,c,t,fn,start,prepare,sought path⟩,cursor,slot,?_,fun o => ?_⟩
  · intro i has
    rw [(sought path grant).blank] at has
    contradiction
  · simp only [HostReserve.enter,HostReserve.VC.Package.Echo.Parent.request,HostReserve.VC.actual,root,show ¬ (3:Nat) = 0 by decide,
      ite_false,fn,start,prepare]
    exact (sought path o).replay

#print axioms actual
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
