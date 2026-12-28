import HostBoxRun

/-! Mixed entry through the canonical byte reader and the existing
    Calls argument check. The stock covers every finite prefix. The
    theorem about successful executions is independent of any global
    checker for programs that combine these operations. -/
namespace Makoto.S1.HostBox
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Request (obs : Obs) where
  fid : Nat
  args : List Raw.Full.Value
  budget : Raw.Budget
  fuel : Nat
  oracle : Oracle
  next : Nat
  tape : Machine.Tape obs
  world : Effects.World
  input : Calls.Oracle := Calls.noInput

abbrev Result (obs : Obs) := Outcome Raw.Window (Memory obs) Raw.Full.Value Raw.Full.Fault

variable {obs : Obs} {p : Schema.Program} {f : Func} {oracle : Oracle}
  {s u : Memory obs} {d : Change obs} {a : Request obs} {bytes : List UInt8}
  {out : Answer Raw.Window (Memory obs) Raw.Full.Value}

def start (a : Request obs) (f : Func) (store : Store) : Memory obs :=
  initial ⟨Calls.boot f a.fid store a.budget a.input,a.world,a.tape⟩ a.next a.fuel

def enter (p : Schema.Program) (a : Request obs) : Result obs :=
  if a.budget.depth = 0 then .rejected .limit 0 0 else
  match p.fns[a.fid]?,Raw.beginAt Raw.machine p a.fid with
  | some f,some c =>
    match Calls.prepare p f a.args with
    | some store => drive Raw.machine (engine obs a.oracle) p f a.budget a.fuel c (start a f store)
    | none => .rejected .invalid 0 0
  | _,_ => .rejected .invalid 0 0

def entry (bytes : List UInt8) (a : Request obs) : Result obs :=
  match Raw.decodeAll bytes with
  | some p => enter p a
  | none => .rejected .invalid 0 0

private theorem unchanged {e : X (Machine.Change obs)} (ok : ordinary s e = .ok d) :
    s.stock.length ≤ d.data.stock.length + 1 := by
  cases e with
  | error => contradiction
  | ok => cases ok; exact Nat.le_succ _

private theorem atMostOne {k : StmtKind} (ok : perform oracle p s k = .ok d) :
    s.stock.length ≤ d.data.stock.length + 1 := by
  unfold perform at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i t got
    cases ok
    obtain ⟨_,_,_,_,_,ran⟩ := allocated got
    simp only [BoxOracle.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,draw,_,_,rfl⟩ := ran
    cases choice : oracle s.next <;> cases stock : s.stock <;>
      simp [BoxOracle.draw,Heap.run,box,choice,stock] at draw
    all_goals obtain ⟨_,rfl⟩ := draw; simp [commit]
  · exact unchanged ok

private theorem cost {C : Type} {cur : Raw.Cursor C} {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs oracle) p f s stack = .ok d) :
    s.stock.length ≤ d.data.stock.length + 1 := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact atMostOne ok
    · cases ok; exact Nat.le_succ _
  · exact unchanged ok
  · cases ok; exact Nat.le_succ _

theorem budget {C : Type} {cur : Raw.Cursor C} {b : Raw.Budget} {c z : Raw.Config C} {n : Nat}
    (path : Live cur (engine obs oracle) p f b n c s z u) :
    s.stock.length ≤ u.stock.length + n := by
  induction path with
  | here => exact Nat.le_refl _
  | more go _ ih =>
    have used := cost go.1
    omega

theorem remaining {c z : Raw.Config Raw.Window} {n : Nat} {store : Store}
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget n c (start a f store) z u)
    (fuel : n < a.fuel) : 0 < u.stock.length := by
  have used := budget path
  simp only [start,initial,List.length_range'] at used
  omega

/-- Shared arguments are part of the fresh-name exclusion set. Only
    the exclusive inventory of the input contributes to conservation. -/
theorem fromBytes (ok : entry bytes a = .success out) :
    ∃ p f c store, Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
      Raw.beginAt Raw.machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      Raw.Full.Correct Raw.machine (engine obs a.oracle) p f a.budget c (start a f store) out ∧
      a.next ≤ out.memory.next ∧ (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, (start a f store).stock = issued ++ out.memory.stock ∧
        BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i p read
  unfold enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i f c idx first
  split at ok <;> try contradiction
  rename_i store init
  have opening := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) init
  have unique : ((engine obs a.oracle).books (start a f store)).Nodup :=
    fresh (by rw [opening.1]; exact opening.2) a.oracle a.next a.fuel
  obtain ⟨le,nodup,issued,stock,grants,perm⟩ := owners unique ok
  refine ⟨p,f,c,store,read,idx,first,init,correct unique ok,le,nodup,issued,stock,grants,?_⟩
  rw [← opening.1]
  exact perm

#print axioms budget
#print axioms remaining
#print axioms fromBytes
end Makoto.S1.HostBox
