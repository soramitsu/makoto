import HostHeapVecFresh
import HostHeapSeriesRun

/-! Track a named local along a straight-line computation. A fresh vector
    establishes the storage condition without any property of incoming
    vectors. A move transfers this condition. Reservation preserves it.
    Each step uses one unit of fuel and at most one fresh name. -/
namespace Makoto.S1.HostReserve.StaticVec.Line
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def tracked (s : Store) (root : Option Nat) : Bool :=
  root.all (storage s)

def edge (p : Schema.Program) (f : Func) (st : Static.St) (root : Option Nat) :
    StmtKind → Option (Static.St × Nat)
  | .Call (some j) (.Fn i) [] [] => do
    return (← build p f st j i,j)
  | .Let j (.Use (.Move src)) => do
    guard (root = some src)
    return (← relocate p f st src j,j)
  | .Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] => do
    guard (root = some j ∧ Calls.gentle f (kind l i j o))
    return (← check p f st l i j o,j)
  | .Drop ⟨j,[]⟩ => do
    guard (Calls.gentle f (.Drop ⟨j,[]⟩) = true)
    return (← Static.atomic p f st (.Drop ⟨j,[]⟩),j)
  | _ => none

def scan (p : Schema.Program) (f : Func) (st : Static.St) (root : Option Nat) :
    Block → Bool
  | [] => false
  | stmt :: rest =>
    if rest.isEmpty then StaticBox.Series.scan p f st [stmt] == some 1 else
      (edge p f st root stmt.kind).any fun (u,j) => scan p f u (some j) rest

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Budget} {c : Config Window} {x next : Window} {op : StmtKind}
  {site : Nat} {loc : Span} {st u : Static.St} {root : Option Nat} {j : Nat}

theorem edgeCases (ok : edge p f st root op = some (u,j)) :
    (∃ i, op = newOp j i ∧ build p f st j i = some u) ∨
    (∃ src, op = moveOp src j ∧ root = some src ∧ relocate p f st src j = some u) ∨
    (∃ l i o, op = kind l i j o ∧ root = some j ∧ Calls.gentle f op = true ∧
      check p f st l i j o = some u) ∨
    (op = .Drop ⟨j,[]⟩ ∧ Calls.gentle f op = true ∧ Static.atomic p f st op = some u) := by
  unfold edge at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Static.guarded,
    Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨_,start,rfl,rfl⟩ := ok
    exact .inl ⟨_,rfl,start⟩
  · obtain ⟨_,known,_,move,rfl,rfl⟩ := ok
    exact .inr (.inl ⟨_,rfl,known,move⟩)
  · obtain ⟨_,⟨known,quiet⟩,_,done,rfl,rfl⟩ := ok
    exact .inr (.inr (.inl ⟨_,_,_,rfl,known,quiet,done⟩))
  · obtain ⟨_,quiet,_,done,rfl,rfl⟩ := ok
    exact .inr (.inr (.inr ⟨rfl,quiet,done⟩))

private theorem gone {t out : Store}
    (ok : dropAt t ⟨j,[]⟩ = some out) : out.locals[j]? = some empty := by
  simp only [dropAt,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨x,pi,y,⟨v,_,_,rfl,_,_,rfl,rfl,rfl⟩,_,_,_,patched,_,replace,rfl⟩ := ok
  cases patched
  have slot := Static.slotEq replace
  exact slot

theorem dropStep (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (quiet : Calls.gentle f (.Drop ⟨j,[]⟩) = true)
    (ok : Static.atomic p f st (.Drop ⟨j,[]⟩) = some u) (oracle : Oracle) :
    ∃ t, HostReserve.perform oracle p s (.Drop ⟨j,[]⟩) = .ok {data := update s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls t) ∧
      Calls.Fixed p f s.host.calls.live.store t ∧ storage t j = true := by
  have safe := Static.atomicOk live.model ok
  cases result : dropAt s.host.calls.live.store ⟨j,[]⟩ with
  | none =>
    simp [Full.perform,result,must,Static.Safe,Static.Named,bind,Except.bind] at safe
  | some t =>
    have step : Full.perform f s.host.calls.live.store (.Drop ⟨j,[]⟩) = .ok {data := t} := by
      simp [Full.perform,result,must,bind,Except.bind,pure,Except.pure]
    rw [step] at safe
    have post : Static.After p f u {data := t} := safe
    have free : ((Calls.touched (.Drop ⟨j,[]⟩)).all
        fun l => !s.host.calls.live.views.contains l) = true := by
      rw [live.shared]
      exact (Bool.and_eq_true_iff.mp quiet).1
    refine ⟨t,?_,live.put closed post.2.2 (live.tickets.atomic ok step),?_,?_⟩
    · change HostBox.ordinary s (Machine.ordinary s.host
        (Calls.perform p s.host.calls (.Drop ⟨j,[]⟩))) = _
      rw [Calls.perform,live.active,free]
      simp only [must,require,ite_true,bind,Except.bind,Calls.inside,step]
      rfl
    · intro l d decl slice
      exact Calls.insideStays (f := f) (k := .Drop ⟨j,[]⟩) (d := {data := t})
        (by simp [Calls.whole]) step
    · unfold storage
      rw [gone result]

theorem continueAt
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (sync : Calls.Synced b c s.host.calls)
    (stock : 0 < s.stock.length) (top : c.live.stack = [.block x])
    (found : machine.fetch x = some (⟨op,site,loc⟩,next))
    (ok : edge p f st root op = some (u,j))
    (names : tracked s.host.calls.live.store root = true) (time : c.ticks < b.steps)
    (oracle : Oracle) (n : Nat) :
    ∃ t : Memory obs, drive machine (HostReserve.engine obs oracle) p f b (n+1) c s =
        (drive machine (HostReserve.engine obs oracle) p f b n
          (Stack.resume c next [] 1) t).before {data := t} ∧
      t.host.calls = Machine.put s.host.calls t.host.calls.live.store ∧
      StaticSite.Frame p f (Calls.viewsOf f) u t.host.calls ∧
      Calls.Fixed p f s.host.calls.live.store t.host.calls.live.store ∧
      tracked t.host.calls.live.store (some j) = true ∧
      s.stock.length ≤ t.stock.length+1 ∧ t.host.world = s.host.world ∧ t.host.tape = s.host.tape := by
  rcases edgeCases ok with ⟨i,rfl,start⟩ | ⟨src,rfl,rfl,pass⟩ |
    ⟨l,i,o,rfl,rfl,quiet,done⟩ | ⟨rfl,quiet,dispose⟩
  · obtain ⟨t,ran,frame,fixed,empty,plan⟩ := buildStep closed live start oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found time rfl,plan]
      rfl
    have named : storage t j = true := by unfold storage; rw [empty]; rfl
    exact ⟨update s t,Stack.proceed top found time ran frame.shape event f n,rfl,frame,fixed,
      named,Nat.le_succ _,rfl,rfl⟩
  · obtain ⟨t,ran,frame,fixed,placed⟩ := moveStep closed live pass oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found time rfl]
      rfl
    have named : storage t j = true := by
      change storage s.host.calls.live.store src = true at names
      unfold storage at names ⊢
      rw [placed]
      exact names
    exact ⟨update s t,Stack.proceed top found time ran frame.shape event f n,rfl,frame,fixed,
      named,Nat.le_succ _,rfl,rfl⟩
  · obtain ⟨a,id,ids,_,_,ran,_,_,frame,fixed,named,_,_,cost,_⟩ :=
      driveReserve live closed sync stock top found done quiet names time oracle f n
    exact ⟨HostReserve.apply oracle s a id ids,ran,rfl,frame,fixed,named,cost,rfl,rfl⟩
  · obtain ⟨t,ran,frame,fixed,named⟩ := dropStep closed live quiet dispose oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found time rfl]
      rfl
    exact ⟨update s t,Stack.proceed top found time ran frame.shape event f n,rfl,frame,fixed,
      named,Nat.le_succ _,rfl,rfl⟩

#print axioms continueAt
end Makoto.S1.HostReserve.StaticVec.Line
