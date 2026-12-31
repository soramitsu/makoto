import HostHeapLayerInvoke

/-! Calls to a body are always charged against the candidate function
    scan. Bodyless primitives still use the allocation rule. Every
    branch and back edge is checked whether or not a runtime oracle
    selects it. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev CallsTo := Func → Option Bound

def Issued (obs : Obs) (p : Schema.Program) (children : CallsTo) :=
  ∀ {g a}, children g = some a → Function obs p g a

def ordinary (p : Schema.Program) : StmtKind → Bool
  | .Call _ (.Fn i) _ _ => p.fns[i]?.any fun g => g.body.isSome
  | _ => false

def user (p : Schema.Program) (f : Func) (children : CallsTo) (st : Static.St) :
    StmtKind → Option (Static.St × Bound)
  | .Call dst (.Fn i) args ghosts => do
    let g ← p.fns[i]?
    guard (g.intrinsic.isNone && Calls.gentle f (.Call dst (.Fn i) args ghosts))
    let u ← Calls.callee StaticFlow.borrow p f st dst i args ghosts
    let bounds ← children g
    return (u,enclosed bounds)
  | _ => none

def edge (p : Schema.Program) (f : Func) (visit : Scan) (children : CallsTo)
    (patience : Nat) (st : Static.St) (site : Nat) (op : StmtKind) :
    Option (Static.St × Bound) :=
  if ordinary p op then user p f children st op
  else Nested.edge p f visit 0 patience st site op

def scan (p : Schema.Program) (f : Func) (children : CallsTo) (patience : Nat) : Nat → Scan
  | _,st,[] => some (st,⟨fun _ => 0,0⟩)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := scan p f children patience d
    let (u,a) ← edge p f visit children patience st x.site x.kind
    let (v,b) ← visit u tail
    return (v,plus a b)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {visit : Scan} {op : StmtKind} {site patience : Nat} {loc : Span}
    {children : CallsTo}

theorem structured (sub : Sound j visit)
    (ok : Nested.edge j.p j.f visit 0 patience st site op = some (u,a)) :
    Runs j st [⟨op,site,loc⟩] u a := by
  unfold Nested.edge at ok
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
  obtain ⟨⟨v,price⟩,pass,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨ran,amount⟩ := Fork.checkedEdge (site := site) (loc := loc)
    (Fork.scanned j.p 0) pass
  exact embed ran amount

theorem checkedEdge (valid : Issued obs j.p children) (sub : Sound j visit)
    (ok : edge j.p j.f visit children patience st site op = some (u,a)) :
    Runs j st [⟨op,site,loc⟩] u a := by
  unfold edge at ok
  split at ok
  · unfold user at ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Bool.and_eq_true,Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,fn,_,⟨plain,quiet⟩,_,edge,_,child,rfl,rfl⟩ := ok
    exact invoke fn plain quiet edge (valid child)
  exact structured sub ok

theorem scanned (j : Job obs) (valid : Issued obs j.p children) (patience d : Nat) :
    Sound j (scan j.p j.f children patience d) := by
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

#print axioms structured
#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
