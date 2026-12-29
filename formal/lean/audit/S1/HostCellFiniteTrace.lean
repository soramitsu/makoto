import HostCellFiniteBytes
import HostCellRunBudget

/-! Reconstruct the finite parent's raw advice through the first spawn.
    Ordinary instructions use the data machine's answers. At the cells
    and the scheduler, recover the steps from the checked handoffs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Trace
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Fuel (Ctrl Tape)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {c t u : Ctrl} {xs ys : Tape} {f : Func}
  {o : Heap.Oracle} {m v : Memory} {n : Nat} {q z child : Start} {s : Chain}

def Ran (p : Schema.Program) (c : Ctrl) (xs : Tape) (t : Ctrl) : Prop :=
  Raw.run Raw.machine p budget c xs = (.running,t)

theorem Ran.append (left : Ran p c xs t) (right : Ran p t ys u) : Ran p c (xs ++ ys) u := by
  unfold Ran at left ⊢
  rw [Raw.splice,left]
  exact right

theorem Ran.cons {a : Raw.Advice}
    (ran : (Raw.step Raw.machine p budget a c).status = .running)
    (later : Ran p (Raw.step Raw.machine p budget a c).state xs u) :
    Ran p c (a::xs) u := by
  unfold Ran
  rw [Raw.run,ran]
  exact later

def collect (p : Schema.Program) (o : Heap.Oracle) (f : Func) :
    Nat → Ctrl → Memory → Tape
  | 0,_,_ => []
  | n+1,c,m =>
    match effectAt Raw.machine (generic o) p f m c.live.stack with
    | .error _ => []
    | .ok d => d.advice ::
        collect p o f n (Raw.step Raw.machine p budget d.advice c).state d.data

theorem ordinary (h : Live Raw.machine (generic o) p f budget n c m t v) :
    (collect p o f n c m).length = n ∧ Ran p c (collect p o f n c m) t := by
  induction h with
  | here => exact ⟨rfl,rfl⟩
  | more go _ ih =>
    rw [collect,go.1]
    exact ⟨congrArg Nat.succ ih.1,.cons go.2.2.1 ih.2⟩

private theorem one {a : Raw.Advice} {op : EchoShared.Op}
    (ok : advance p budget q op a = some t) : Ran p q.ctrl [a] t := by
  obtain ⟨_,_,_,_,ran,rfl⟩ := stepped ok
  exact .cons ran rfl

private theorem grouped {kind : Tasks.Kind}
    (ok : unwrapPath p budget q kind true = some t) : Ran p q.ctrl Fuel.moves t := by
  simp only [unwrapPath,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    beq_iff_eq] at ok
  obtain ⟨_,selected,_,running,_,pop,next⟩ := ok
  exact (one selected).append (.cons running (.cons pop (one next)))

private theorem granted {kind : Tasks.Kind}
    (ok : unwrap p budget q kind = some (z,none)) : Ran p q.ctrl Fuel.moves z.ctrl := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,value,frame,_,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,_,_,_,ctrl,path,_,_,_,_,rfl,_⟩ := ok
    exact grouped path
  · cases kind <;> simp [Option.bind_eq_some_iff] at ok

theorem setup (h : Setup p s) :
    Ran p s.first.before.ctrl (Fuel.group ++ Fuel.group) (s.success grant).ctrl := by
  have first : Ran p s.first.before.ctrl Fuel.group (s.mid grant).ctrl :=
    (one (made h.make).step).append ((one h.wrap).append (granted h.first))
  obtain ⟨_,_,a,b⟩ := counterParts h.path
  exact first.append ((one a).append ((one (b 2)).append (granted h.second)))

theorem visit {ops : List EchoShared.Op} (h : Visits p budget q ops z) :
    Ran p q.ctrl (List.replicate ops.length {}) z.ctrl := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ran _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons ran ih

theorem toSpawn (h : Spawned p s z child) :
    ∃ c xs, Raw.beginAt Raw.machine p 10 = some c ∧ xs.length = 136 ∧
      Raw.run Raw.machine p budget c xs = (.running,z.ctrl) := by
  obtain ⟨f,q,r,a,start,path,arr,_⟩ := h.actual
  obtain ⟨c,t,entry,_,before⟩ := start.state
  obtain ⟨countA,init⟩ := ordinary (before grant)
  obtain ⟨countB,short⟩ := ordinary (path grant).result.1
  have current : Ran p q.ctrl [{}] (after q scheduler p).ctrl :=
    .cons arr.entry.callStep.2.1 rfl
  obtain ⟨seed,read⟩ := arr.routes grant
  obtain ⟨countC,top⟩ := ordinary seed.result.1
  obtain ⟨countD,accept⟩ := ordinary read.result.1
  have whole := (((((init.append (setup h.setup)).append short).append current).append top).append
    accept).append (visit arr.visits)
  refine ⟨c,_,entry,?_,whole⟩
  simp only [List.length_append,List.length_replicate,countA,countB,countC,countD]
  rfl

#print axioms ordinary
#print axioms setup
#print axioms visit
#print axioms toSpawn

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Trace
