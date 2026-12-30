import HostHeapReentrantInvoke

/-! A direct edge must point into the chosen set. Locals and the
    allocating primitive need no table edge. The branch combinators'
    cost fields are only bookkeeping. Only the states and the exact
    typed callee edges are used to establish progress. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Issued (obs : Obs) (p : Schema.Program) (ids : List Nat) (n : Nat) :=
  ∀ {i g}, i ∈ ids → p.fns[i]? = some g → Function obs p g n

def user (p : Schema.Program) (f : Func) (ids : List Nat) (st : Static.St) :
    StmtKind → Option Static.St
  | .Call dst (.Fn i) args ghosts => do
    guard (i ∈ ids)
    let g ← p.fns[i]?
    guard (g.intrinsic.isNone && Calls.gentle f (.Call dst (.Fn i) args ghosts))
    Calls.callee StaticFlow.borrow p f st dst i args ghosts
  | _ => none

def simple (p : Schema.Program) (f : Func) (ids : List Nat) (st : Static.St)
    (op : StmtKind) : Option Static.St :=
  match Across.localStep p f st op with
  | some u => some u
  | none => match Across.allocation p f st op with
    | some u => some u
    | none => user p f ids st op

def edge (p : Schema.Program) (f : Func) (visit : Scan) (ids : List Nat) (patience : Nat)
    (st : Static.St) (site : Nat) : StmtKind → Option (Static.St × Bound)
  | .If cond yes no => do
    guard (Calls.gentle f (.If cond yes no))
    let (.Bool,mid) ← Static.operand p f st cond | none
    let (u,a) ← visit mid yes
    let (v,b) ← visit mid no
    let z ← Static.meet [u,v]
    return (z,branches a b)
  | .Switch op xs => switched p f visit st op xs
  | .While h cond inv decs body _ => infer p f visit ⟨site,h,cond,inv,decs,body⟩ patience st
  | op => (simple p f ids st op).map fun z => (z,⟨fun _ => 0,0⟩)

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Scan
  | _,st,[] => some (st,⟨fun _ => 0,0⟩)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := scan p f ids patience d
    let (u,a) ← edge p f visit ids patience st x.site x.kind
    let (v,b) ← visit u tail
    return (v,plus a b)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a : Bound} {xs ys rest : Block} {x : Window}
    {visit : Scan} {op : StmtKind} {site patience : Nat} {loc : Span}
    {ids : List Nat}

theorem atomicStep (valid : Issued obs j.p ids n)
    (ok : simple j.p j.f ids st op = some u) :
    Runs (n+1) j st [⟨op,site,loc⟩] u := by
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
    (ok : edge j.p j.f visit ids patience st site op = some (u,a)) :
    Runs (n+1) j st [⟨op,site,loc⟩] u := by
  unfold edge at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,_,_,tested,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,_,left,_,_,right,_,meet,rfl,rfl⟩ := ok
    exact branch quiet tested (sub left) (sub right) meet
  · exact selection sub ok
  · rename_i h cond inv decs body flag
    exact checkedLoop (flag := flag) (loc := loc) sub ok
  obtain ⟨v,pass,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact atomicStep valid pass

theorem scanned (j : Job obs) (valid : Issued obs j.p ids n) (patience d : Nat) :
    Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code u a ok
    cases code <;> cases ok
    exact empty
  | succ d ih =>
    intro st code u a ok
    cases code with
    | nil => cases ok;exact empty
    | cons head tail =>
      rcases head with ⟨k,site,loc⟩
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,_,one,_,_,more,rfl,rfl⟩ := ok
      exact thenDo (checkedEdge (loc := loc) valid ih one) (ih more)

#print axioms atomicStep
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
