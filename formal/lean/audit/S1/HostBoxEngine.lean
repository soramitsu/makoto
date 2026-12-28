import HostEngine
import DataBoxOracleOwners

/-! One execution may enter a function, complete a host operation,
    allocate a fallible box and return to a suspended caller. Use
    HostLive.Machine on every non-allocation effect. The host history
    and tape belong only to host calls. Every allocation uses the same
    oracle cursor and stock across the entire stack. -/
namespace Makoto.S1.HostBox
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Obs := Machine.Obs
abbrev Oracle := BoxOracle.Oracle

structure Memory (obs : Obs) where
  host : Machine.Memory obs
  next : Nat
  stock : List Nat

abbrev Change (obs : Obs) := Reply (Memory obs) Raw.Full.Value

variable {obs : Obs} {oracle : Oracle} {p : Schema.Program} {f : Func}
  {s : Memory obs} {d : Change obs} {k : StmtKind} {l i : Nat} {o : Schema.Operand}
  {t : BoxOracle.State}

def box (s : Memory obs) : BoxOracle.State :=
  ⟨s.host.calls.live.store,s.next,s.stock⟩

def commit (s : Memory obs) (t : BoxOracle.State) : Memory obs :=
  ⟨{s.host with calls := Machine.put s.host.calls t.store},t.next,t.stock⟩

def marked (p : Schema.Program) : StmtKind → Bool
  | .Call _ (.Fn i) _ _ =>
    match p.fns[i]?.bind (·.intrinsic) with
    | some (.Heap .BoxTryNew) => true
    | _ => false
  | _ => false

def clear (m : Calls.State) (k : StmtKind) : Bool :=
  (Calls.touched k).all fun l => !m.live.views.contains l

def allocate (oracle : Oracle) (p : Schema.Program) (s : Memory obs)
    (k : StmtKind) : Option BoxOracle.State := do
  let f ← p.fns[s.host.calls.live.fid]?
  let (l,i,o) ← BoxOracle.select k
  guard (clear s.host.calls k)
  let _ ← BoxOracle.inputType p f i
  BoxOracle.install oracle (box s) l o

def ordinary (s : Memory obs) : X (Machine.Change obs) → X (Change obs)
  | .error e => .error e
  | .ok a => .ok ⟨{s with host := a.data},a.advice,a.result⟩

def perform (oracle : Oracle) (p : Schema.Program) (s : Memory obs) (k : StmtKind) : X (Change obs) :=
  if marked p k then
    match allocate oracle p s k with
    | some t => .ok {data := commit s t}
    | none => .error .invalid
  else ordinary s (Machine.perform p s.host k)

def engine (obs : Obs) (oracle : Oracle) : Engine (Memory obs) Raw.Full.Value Raw.Full.Fault where
  perform p _ := perform oracle p
  branch s c := ordinary s ((Machine.engine obs).branch s.host c)
  shape p f s := (Machine.engine obs).shape p f s.host
  finish p f s := (Machine.engine obs).finish p f s.host
  owned s := (Machine.engine obs).owned s.host ++ s.stock
  gone s := (Machine.engine obs).gone s.host
  held := Raw.Full.Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

theorem books (oracle : Oracle) (s : Memory obs) :
    (engine obs oracle).books s = Calls.engine.books s.host.calls ++ s.stock := by
  simp [Engine.books,engine,Machine.engine]

theorem allocated (ok : allocate oracle p s k = some t) :
    ∃ l i o, k = .Call (some l) (.Fn i) [.Value o] [] ∧
      clear s.host.calls k = true ∧ BoxOracle.install oracle (box s) l o = some t := by
  simp only [allocate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded] at ok
  obtain ⟨_,_,l,i,o,pick,_,free,_,_,run⟩ := ok
  exact ⟨l,i,o,BoxOracle.listed pick,free,run⟩

private theorem same {r : BoxOracle.State} {j : Nat} (other : j ≠ l) (left : j ∉ Calls.moved o)
    (run : BoxOracle.install oracle r l o = some t) : Calls.Same j r.store t.store := by
  simp only [BoxOracle.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,BoxOracle.delivered] at run
  obtain ⟨x,m,read,_,u,drew,_,stored,rfl⟩ := run
  have draw : Calls.Same j m u.store := by
    cases choice : oracle r.next <;> cases stock : r.stock <;>
      simp [BoxOracle.draw,Heap.run,choice,stock] at drew
    all_goals obtain ⟨_,rfl⟩ := drew; exact ⟨rfl,rfl⟩
  exact (Calls.operandSame left read).trans (draw.trans (Calls.assignSame other stored))

theorem views (ok : allocate oracle p s k = some t) :
    t.store.locals.length = s.host.calls.live.store.locals.length ∧
    ∀ j ∈ s.host.calls.live.views, t.store.locals[j]? = s.host.calls.live.store.locals[j]? := by
  obtain ⟨l,i,o,rfl,free,run⟩ := allocated ok
  have atOther : ∀ j, j ∉ l :: Calls.moved o → Calls.Same j s.host.calls.live.store t.store := by
    intro j away
    simp only [List.mem_cons,not_or] at away
    exact same away.1 away.2 run
  obtain ⟨j,away⟩ := Calls.outside (l :: Calls.moved o)
  refine ⟨(atOther j away).1,fun x inside => (atOther x ?_).2⟩
  simpa [Calls.touched,Calls.claimed] using Calls.outsideViews free x inside

theorem kept (ok : allocate oracle p s k = some t) :
    Kept (engine obs oracle) s {data := commit s t} := by
  obtain ⟨len,stable⟩ := views ok
  obtain ⟨l,i,o,_,_,run⟩ := allocated ok
  have balance := BoxOracle.installed run
  constructor
  · intro a
    have eq := balance.1 a
    simp only [BoxOracle.books,List.count_append,emitted,List.count_nil,Nat.add_zero,box] at eq
    have active := Calls.kept (a := a) (x := s.host.calls.live) len stable eq
    simp only [books,commit,Machine.put,List.count_append,Calls.booksCount,
      Calls.State.acts,Calls.totalCons,emitted,List.count_nil,Nat.add_zero]
    omega
  · have before : s.host.calls.live.store.retired <:+ t.store.retired := balance.2
    obtain ⟨pre,eq⟩ := before
    refine ⟨pre,?_⟩
    simp only [engine,Machine.engine,Calls.engine,commit,Machine.put,Calls.State.acts,
      List.flatMap_cons,← eq,List.append_assoc]

private theorem original {a : Machine.Change obs} (ok : Kept (Machine.engine obs) s.host a) :
    Kept (engine obs oracle) s ⟨{s with host := a.data},a.advice,a.result⟩ := by
  refine ⟨fun i => ?_,ok.2⟩
  have eq : emitted (engine obs oracle) a.result = emitted (Machine.engine obs) a.result := by
    cases a.result <;> rfl
  have old : (Calls.engine.books a.data.calls).count i +
      (emitted (Machine.engine obs) a.result).count i = (Calls.engine.books s.host.calls).count i :=
    ok.1 i
  simp only [books,eq,List.count_append]
  omega

private theorem performed (f : Func) (ok : perform oracle p s k = .ok d) :
    Kept (engine obs oracle) s d ∧ Listed d k := by
  unfold perform at ok
  split at ok
  · cases alloc : allocate oracle p s k with
    | none => rw [alloc] at ok; contradiction
    | some t =>
      rw [alloc] at ok
      cases ok
      obtain ⟨l,i,o,rfl,_⟩ := allocated alloc
      exact ⟨kept alloc,false,rfl⟩
  · cases act : Machine.perform p s.host k with
    | error e => rw [act] at ok; contradiction
    | ok a =>
      rw [act] at ok
      cases ok
      have law := Machine.lawful obs
      have listed := law.lists p f s.host k a act
      refine ⟨original (law.keeps p f s.host k a act),?_⟩
      cases k <;> exact listed

theorem lawful (obs : Obs) (oracle : Oracle) : Lawful (engine obs oracle) where
  keeps p f s k d ok := (performed (f := f) ok).1
  lists p f s k d ok := (performed (f := f) ok).2
  tests s c d ok := by
    change ordinary s ((Machine.engine obs).branch s.host c) = .ok d at ok
    cases act : (Machine.engine obs).branch s.host c with
    | error e => rw [act] at ok; contradiction
    | ok a =>
      rw [act] at ok
      cases ok
      obtain ⟨balance,advice⟩ := (Machine.lawful obs).tests s.host c a act
      exact ⟨original balance,advice⟩

#print axioms views
#print axioms lawful
end Makoto.S1.HostBox
