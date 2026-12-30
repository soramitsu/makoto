import HostHeapUnwindLoop
import HostHeapEarlyCheck

/-! Check both arms and every typed switch branch. Combine the
    original block's exits with those of its reachable suffix.
    A jump bypasses the remaining blocks up to its target. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
open Early (Fits Exits Back)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def edge (p : Schema.Program) (f : Func) (visit : Scan) (ids : List Nat) (patience : Nat)
    (st : Static.St) (site : Nat) : StmtKind → Option Static.Out
  | .If cond yes no => do
    guard (Calls.gentle f (.If cond yes no))
    let (.Bool,mid) ← Static.operand p f st cond | none
    let u ← visit mid yes
    let v ← visit mid no
    return merged [u,v]
  | .Switch op xs => switched p visit f st op xs
  | .While h cond inv decs body _ =>
    (Static.settle (pass p f visit ⟨site,h,cond,inv,decs,body⟩) patience st).map result
  | .Break d => some ⟨none,[(true,d,st)]⟩
  | .Continue d => some ⟨none,[(false,d,st)]⟩
  | .Return arg => do
    guard (Across.exit p f st (.Return arg))
    return ⟨none,[]⟩
  | op => (Reentrant.simple p f ids st op).map fun u => ⟨some u,[]⟩

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Scan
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
    {visit : Scan} {op : StmtKind} {site patience : Nat} {loc : Span}
    {ids : List Nat} {r' : Static.Round}

theorem checkedLoop {flag : Bool} (sub : Sound n j visit)
    (ok : Static.settle (pass j.p j.f visit l) patience st = some r') :
    Runs n j st [instruction l flag loc] (result r') := by
  obtain ⟨inv,subtype,good,back⟩ := Static.settled (p := j.p) (f := j.f) ok
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Early.Reach.zero
  rename_i d
  obtain ⟨y,found,after⟩ := Series.head pos
  simp only [Room] at room
  have start := enter (tick := tick) (k := k) found ready (by omega)
  have time : Room j (tick+1) s d := ⟨by omega,by omega⟩
  have run := repeated (l := l) (turn sub good) back (ready.weaken subtype)
    (by omega : j.saved.length+1+d ≤ j.b.depth) (by omega) time true (.block y::k)
  refine Early.Reach.one start rfl (Early.Reach.bind run ?_)
  intro i z h t _ paid post
  rcases post with go|⟨rfl,held⟩
  · exact Early.Reach.here paid (.inl go.skip)
  exact Early.Reach.here paid (.inr ⟨y,rfl,after,held⟩)

theorem checkedEdge (valid : Early.Issued obs j.p ids n) (sub : Sound (n+1) j visit)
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
    exact lift (Early.early exit)
  obtain ⟨_,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact lift (Early.atomicStep valid pass)

theorem scanned (j : Job obs) (valid : Early.Issued obs j.p ids n) (patience d : Nat) :
    Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code a ok
    cases code <;> cases ok
    exact lift Early.empty
  | succ d ih =>
    intro st code a ok
    cases code with
    | nil => cases ok;exact lift Early.empty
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

#print axioms checkedLoop
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
