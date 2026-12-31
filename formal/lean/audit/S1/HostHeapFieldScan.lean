import HostHeapFieldEffect

/-! Apply structural steps at any nesting depth. Delegate primitive,
    direct and recursive calls to the same loan-aware contracts. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Borrow (Issued)

def simple (p : Schema.Program) (f : Func) (ids : List Nat) (st : Static.St)
    (op : StmtKind) : Option Static.St :=
  match localCheck p f st op with
  | some u => some u
  | none => Borrow.simple p f ids st op

def edge (p : Schema.Program) (f : Func) (visit : Unwind.Scan) (ids : List Nat) (patience : Nat)
    (st : Static.St) (site : Nat) : StmtKind → Option Static.Out
  | .If cond yes no => do
    guard (Calls.gentle f (.If cond yes no))
    let (.Bool,mid) ← Static.operand p f st cond | none
    let u ← visit mid yes
    let v ← visit mid no
    return merged [u,v]
  | .Switch op xs => Unwind.switched p visit f st op xs
  | .While h cond inv decs body _ =>
    (Static.settle (Unwind.pass p f visit ⟨site,h,cond,inv,decs,body⟩) patience st).map result
  | .Break d => some ⟨none,[(true,d,st)]⟩
  | .Continue d => some ⟨none,[(false,d,st)]⟩
  | .Return arg => do
    guard (Across.exit p f st (.Return arg))
    return ⟨none,[]⟩
  | op => (simple p f ids st op).map fun u => ⟨some u,[]⟩

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Unwind.Scan
  | _,st,[] => some ⟨some st,[]⟩
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := scan p f ids patience d
    let a ← edge p f visit ids patience st x.site x.kind
    match a.next with
    | none => if tail.isEmpty then some a else none
    | some u =>
      let b ← visit u tail
      return ⟨b.next,a.exits ++ b.exits⟩

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {visit : Unwind.Scan} {op : StmtKind} {site patience : Nat} {loc : Span}
    {ids : List Nat} {r' : Static.Round}

theorem localStep {op : StmtKind} {site : Nat} {loc : Span} (ok : localCheck j.p j.f st op = some u) :
    Borrow.Runs n j st [⟨op,site,loc⟩] ⟨some u,[]⟩ := by
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Borrow.Reach.zero
  rename_i d
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨t,ran,fixed,frame,valid,plan⟩ :=
    effect (site := site) (loc := loc) names ready.frame
      (Calls.declaredParts ready.declared).2.1 ok j.oracle
  have live : Ready j u (put s 0 s.stock t) :=
    ⟨ready.declared,⟨ready.active.fn,ready.active.views,ready.active.back⟩,frame,
      ready.sized.fixed fixed,ready.aligned⟩
  have one : j.path 1 tick (.block x::k) s (tick+1) (.block y::k) (put s 0 s.stock t) := by
    apply advance (mark := .next) (a := {}) live
    · rw [effectAt,found];exact ran
    rw [Static.fetched' (k := k) rfl found (by change tick < j.b.steps;omega) rfl,plan]
    rfl
  refine Borrow.Reach.one one rfl (Borrow.Reach.here ?_ ⟨valid,.inr ⟨y,rfl,after,u,rfl,live⟩⟩)
  change tick+1+d ≤ j.b.steps ∧ d ≤ s.stock.length
  constructor <;> omega


theorem atomicStep (valid : Issued obs j.p ids n)
    (ok : simple j.p j.f ids st op = some u) :
    Borrow.Runs (n+1) j st [⟨op,site,loc⟩] ⟨some u,[]⟩ := by
  unfold simple at ok
  split at ok
  · cases ok
    exact localStep (by assumption)
  exact Borrow.atomicStep valid ok

theorem checkedEdge (valid : Issued obs j.p ids n) (sub : Borrow.Sound (n+1) j visit)
    (ok : edge j.p j.f visit ids patience st site op = some a) :
    Borrow.Runs (n+1) j st [⟨op,site,loc⟩] a := by
  unfold edge at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,_,_,tested,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    exact Borrow.branch quiet tested (sub left) (sub right)
  · exact Borrow.selection sub ok
  · obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Borrow.checkedLoop (loc := loc) sub pass
  · cases ok;exact Borrow.jump true _
  · cases ok;exact Borrow.jump false _
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,exit,rfl⟩ := ok
    exact Borrow.early exit
  obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact atomicStep valid pass

theorem scanned (j : Job obs) (valid : Issued obs j.p ids n) (patience d : Nat) :
    Borrow.Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code a ok
    cases code <;> cases ok
    exact Borrow.empty
  | succ d ih =>
    intro st code a ok
    cases code with
    | nil => cases ok;exact Borrow.empty
    | cons head tail =>
      rcases head with ⟨k,site,loc⟩
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨first,pass,more⟩ := ok
      split at more
      · cases tail <;> cases more
        exact checkedEdge (loc := loc) valid ih pass
      · rename_i u next
        obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        exact Borrow.thenDo (checkedEdge (loc := loc) valid ih pass) next (ih run)

#print axioms localStep
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
