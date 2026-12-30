import HostHeapStoragePath

/-! A single transition is enough for each supported primitive,
    even if the request consumes neither a draw nor fresh storage.
    The scanner never assumes that a reservation succeeds. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def simple (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Option Static.St
  | .Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] => do
    guard (Calls.gentle f (HostReserve.kind l i j o))
    StaticVec.check p f st l i j o
  | .Call (some src) (.Fn maker) [] [] => StaticVec.build p f st src maker
  | .Call (some l) (.Fn i) [.Value o] [] => do
    guard (Calls.gentle f (call l i o))
    BoxOracle.check p f st l i o
  | op => Across.localStep p f st op

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {site : Nat} {loc : Span} {op : StmtKind}

theorem effect (live : Ready j st s) (valid : Named s)
    (stock : 0 < s.stock.length) (ok : simple j.p j.f st op = some u) :
    Action j.p j.f u s op j.oracle site loc := by
  have good := (Calls.declaredParts live.declared).2.1
  obtain ⟨id,ids,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
  unfold simple at ok
  split at ok
  · obtain ⟨_,quiet,check⟩ := Option.bind_eq_some_iff.mp ok
    exact reserved valid good live.frame eq check (Static.guarded.mp quiet)
  · obtain ⟨t,ran,frame,fixed,names,next⟩ := newEffect valid good live.frame ok j.oracle
    exact ⟨⟨t,s.next,s.stock⟩,ran,frame,fixed,names,Nat.le_succ _,next site loc⟩
  · obtain ⟨_,quiet,check⟩ := Option.bind_eq_some_iff.mp ok
    exact boxed valid good live.frame eq check (Static.guarded.mp quiet)
  obtain ⟨t,ran,fixed,frame,names,next⟩ :=
    localEffect (site := site) (loc := loc) valid live.frame good ok j.oracle
  exact ⟨⟨t,s.next,s.stock⟩,ran,frame,fixed,names,Nat.le_succ _,next⟩

theorem atomicStep (ok : simple j.p j.f st op = some u) :
    Runs n j st [⟨op,site,loc⟩] ⟨some u,[]⟩ := by
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Early.Reach.zero
  rename_i d
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨t,ran,frame,fixed,valid,cost,plan⟩ :=
    effect (site := site) (loc := loc) ready names (by omega) ok
  have live : Ready j u (commit s t) :=
    ⟨ready.declared,⟨ready.active.fn,ready.active.views,ready.active.back⟩,frame,
      ready.sized.fixed fixed,ready.aligned⟩
  have one : j.path 1 tick (.block x::k) s (tick+1) (.block y::k) (commit s t) := by
    apply advance (mark := .next) (a := {}) live
    · rw [effectAt,found];exact ran
    rw [Static.fetched' (k := k) rfl found (by change tick < j.b.steps;omega) rfl,plan]
    rfl
  refine Early.Reach.one one rfl (Early.Reach.here ?_ ⟨valid,.inr ⟨y,rfl,after,u,rfl,live⟩⟩)
  change tick+1+d ≤ j.b.steps ∧ d ≤ t.stock.length
  constructor <;> omega

#print axioms effect
#print axioms atomicStep
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
