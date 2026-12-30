import HostHeapNestedSwitch
import HostHeapNestedInfer

/-! A compositional static scan. Sequence, conditional, switch and
    while recurse structurally in the checked root. The remaining
    instructions use the checked block scanner for direct callees. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def edge (p : Schema.Program) (f : Func) (visit : Scan) (direct patience : Nat)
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
  | op => (Fork.edge p (Fork.scan p direct) f st op).map fun r => (r.1,atom r.2)

def scan (p : Schema.Program) (f : Func) (direct patience : Nat) : Nat → Scan
  | _,st,[] => some (st,⟨fun _ => 0,0⟩)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := scan p f direct patience d
    let (u,a) ← edge p f visit direct patience st x.site x.kind
    let (v,b) ← visit u tail
    return (v,plus a b)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {visit : Scan} {op : StmtKind} {site direct patience : Nat} {loc : Span}

theorem checkedEdge (sub : Sound j visit)
    (ok : edge j.p j.f visit direct patience st site op = some (u,a)) :
    Runs j st [⟨op,site,loc⟩] u a := by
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
  obtain ⟨⟨v,price⟩,pass,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨ran,amount⟩ := Fork.checkedEdge (site := site) (loc := loc)
    (Fork.scanned j.p direct) pass
  exact embed ran amount

theorem scanned (j : Job obs) (direct patience d : Nat) :
    Sound j (scan j.p j.f direct patience d) := by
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
      exact thenDo (checkedEdge (loc := loc) ih one) (ih more)

#print axioms checkedEdge
#print axioms scanned
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
