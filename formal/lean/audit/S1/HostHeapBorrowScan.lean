import HostHeapBorrowInvoke

/-! Resolve recognized primitives directly and user calls through
    the declared set of functions. Neither an unproved declaration
    nor an unresolved target admits an execution. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Issued (obs : Obs) (p : Schema.Program) (ids : List Nat) (n : Nat) :=
  ∀ {i g}, i ∈ ids → p.fns[i]? = some g → Function obs p g n

def simple (p : Schema.Program) (f : Func) (ids : List Nat) (st : Static.St)
    (op : StmtKind) : Option Static.St :=
  match Storage.simple p f st op with
  | some u => some u
  | none => Reentrant.user p f ids st op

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

theorem atomicStep (valid : Issued obs j.p ids n)
    (ok : simple j.p j.f ids st op = some u) :
    Runs (n+1) j st [⟨op,site,loc⟩] ⟨some u,[]⟩ := by
  unfold simple at ok
  split at ok
  · cases ok
    exact primitive (by assumption)
  unfold Reentrant.user at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,mem,_,fn,_,⟨plain,quiet⟩,pass⟩ := ok
  exact invoke fn plain quiet pass (valid mem fn)

theorem checkedLoop {flag : Bool} (sub : Sound n j visit)
    (ok : Static.settle (Unwind.pass j.p j.f visit l) patience st = some r') :
    Runs n j st [instruction l flag loc] (result r') := by
  obtain ⟨inv,subtype,good,back⟩ := Static.settled (p := j.p) (f := j.f) ok
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨y,found,after⟩ := Series.head pos
  simp only [Room] at room
  have start := enter (tick := tick) (k := k) found ready (by omega)
  have time : Room j (tick+1) s d := ⟨by omega,by omega⟩
  have run := repeated (l := l) (turn sub good) back names (ready.weaken subtype)
    (by omega : j.saved.length+1+d ≤ j.b.depth) (by omega) time true (.block y::k)
  refine Reach.one start rfl (Reach.bind run ?_)
  intro i z h t _ paid post
  obtain ⟨heldNames,post⟩ := post
  rcases post with go|⟨rfl,held⟩
  · exact Reach.here paid ⟨heldNames,.inl go.skip⟩
  exact Reach.here paid ⟨heldNames,.inr ⟨y,rfl,after,held⟩⟩

theorem checkedEdge (valid : Issued obs j.p ids n) (sub : Sound (n+1) j visit)
    (ok : edge j.p j.f visit ids patience st site op = some a) :
    Runs (n+1) j st [⟨op,site,loc⟩] a := by
  unfold edge at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,_,_,tested,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    exact branch quiet tested (sub left) (sub right)
  · exact selection sub ok
  · obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact checkedLoop (loc := loc) sub pass
  · cases ok;exact jump true _
  · cases ok;exact jump false _
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,exit,rfl⟩ := ok
    exact early exit
  obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact atomicStep valid pass

theorem scanned (j : Job obs) (valid : Issued obs j.p ids n) (patience d : Nat) :
    Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code a ok
    cases code <;> cases ok
    exact empty
  | succ d ih =>
    intro st code a ok
    cases code with
    | nil => cases ok;exact empty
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
        exact thenDo (checkedEdge (loc := loc) valid ih pass) next (ih run)

#print axioms atomicStep
#print axioms checkedLoop
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
