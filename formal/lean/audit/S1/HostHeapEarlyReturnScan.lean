import HostHeapEarlyInvoke
import HostHeapReentrantScan

/-! A successful scan carries an optional continuation state.
    Returning in the middle of a branch is supported. An unreachable
    suffix after an unconditional exit is refused. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Reentrant (simple user)

def Issued (obs : Obs) (p : Schema.Program) (ids : List Nat) (n : Nat) :=
  ∀ {i g}, i ∈ ids → p.fns[i]? = some g → Function obs p g n

def edge (p : Schema.Program) (f : Func) (visit : Scan) (ids : List Nat) (patience : Nat)
    (st : Static.St) (site : Nat) : StmtKind → Option (Option Static.St)
  | .If cond yes no => do
    guard (Calls.gentle f (.If cond yes no))
    let (.Bool,mid) ← Static.operand p f st cond | none
    let u ← visit mid yes
    let v ← visit mid no
    return merge [u,v]
  | .Switch op xs => switched p visit f st op xs
  | .While h cond inv decs body _ =>
    (infer p f visit ⟨site,h,cond,inv,decs,body⟩ patience st).map some
  | .Return arg => do
    guard (Across.exit p f st (.Return arg))
    return none
  | op => (simple p f ids st op).map some

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Scan
  | _,st,[] => some (some st)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := scan p f ids patience d
    let next ← edge p f visit ids patience st x.site x.kind
    match next with
    | some u => visit u tail
    | none => if tail.isEmpty then some none else none

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Option Static.St} {xs ys rest : Block} {x : Window}
    {visit : Scan} {op : StmtKind} {site patience : Nat} {loc : Span}
    {ids : List Nat}

theorem atomicStep (valid : Issued obs j.p ids n)
    (ok : simple j.p j.f ids st op = some u) :
    Runs (n+1) j st [⟨op,site,loc⟩] (some u) := by
  unfold simple at ok
  split at ok
  · cases ok
    exact embed (Across.ordinary (by assumption)) (by decide)
  split at ok
  · rename_i z selected
    cases ok
    simp only [Across.allocation,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Prod.exists] at selected
    obtain ⟨l,i,arg,which,_,quiet,alloc⟩ := selected
    unfold BoxOracle.select at which
    split at which <;> try contradiction
    cases which
    exact embed (Across.allocate alloc quiet) (by decide)
  unfold user at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,mem,_,fn,_,⟨plain,quiet⟩,pass⟩ := ok
  exact invoke fn plain quiet pass (valid mem fn)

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
      obtain ⟨next,pass,more⟩ := ok
      cases next with
      | some u => exact thenDo (checkedEdge (loc := loc) valid ih pass) (ih more)
      | none =>
        cases tail <;> cases more
        exact checkedEdge (loc := loc) valid ih pass

#print axioms atomicStep
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
