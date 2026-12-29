import DataCallGuardHistory

/-! Track an arbitrary finite list of unequal slot pairs. A branch
    may forget facts from either side at the join. At a loop header
    every required fact must be supplied again by the body. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

open Facts (Valid prune)
abbrev Pairs := List (Nat × Nat)
abbrev Mark := Option (Nat × Nat × Nat × Bool)
variable {sites : List Site} {fid : Nat} {u v out : Pairs} {mark : Mark}
    {l : Loop} {phase : Phase} {sp : Spine Window} {w next : Window} {x : Stmt}

def extra (p : Program) (fid : Nat) (u : Pairs) : List Term :=
  match p.fns[fid]? with
  | some f => Facts.facts (Facts.select f u)
  | _ => []

def Flag (m : Store) : Mark → Prop
  | some (i,j,h,positive) => Test m i j h positive
  | none => True

def localOnly : StmtKind → Bool
  | .Let .. | .Assign .. | .Ghost .. | .Drop .. | .BoundsCheck .. | .RangeCheck ..
  | .VariantCheck .. | .Unreachable => true
  | _ => false

def learnAt (u : Pairs) (i j : Nat) (yes : Bool) := if yes then (i,j)::u else u

/-- Innermost first. A continue must restore the header facts and a
    break must restore the assumptions at the following statement. -/
abbrev Routes := List (Pairs × Pairs)

def allows (routes : Routes) (depth : Nat) (leave : Bool) (u : Pairs) : Bool :=
  match routes[depth]? with
  | some (header,after) => decide ((if leave then after else header) ⊆ u)
  | none => false

inductive Code (p : Program) (sites : List Site) (fid : Nat) :
    Routes → Pairs → Mark → Block → Pairs → Prop where
  | nil {routes : Routes} {u : Pairs} : Code p sites fid routes u none [] u
  | localOp {routes : Routes} {u out : Pairs} {x : Stmt} {rest : Block}
      (basic : localOnly x.kind = true)
      (later : Code p sites fid routes (prune (touched x.kind) u) none rest out) :
      Code p sites fid routes u none (x::rest) out
  | record {routes : Routes} {u out : Pairs} {i j h site : Nat} {span : Span} {positive : Bool} {rest : Block}
      (left : i ≠ h) (right : j ≠ h)
      (later : Code p sites fid routes (prune (touched (compare h i j positive)) u)
        (some (i,j,h,positive)) rest out) :
      Code p sites fid routes u none (⟨compare h i j positive,site,span⟩::rest) out
  | choose {routes : Routes} {u a b shared out : Pairs} {h site : Nat} {span : Span} {yes no rest : Block}
      (left : Code p sites fid routes u none yes a) (right : Code p sites fid routes u none no b)
      (agree : shared ⊆ a ∧ shared ⊆ b)
      (later : Code p sites fid routes shared none rest out) :
      Code p sites fid routes u none (⟨.If (.Copy h) yes no,site,span⟩::rest) out
  | split {routes : Routes} {u a b shared out : Pairs} {i j h site : Nat} {span : Span}
      {yes no rest : Block} {positive : Bool}
      (left : Code p sites fid routes (learnAt u i j positive) none yes a)
      (right : Code p sites fid routes (learnAt u i j (!positive)) none no b)
      (agree : shared ⊆ a ∧ shared ⊆ b)
      (later : Code p sites fid routes shared none rest out) :
      Code p sites fid routes u (some (i,j,h,positive)) (⟨.If (.Copy h) yes no,site,span⟩::rest) out
  | direct {routes : Routes} {u out : Pairs} {k site : Nat} {span : Span} {rest : Block} {g : Func}
      {dst : Option Nat} {xs : List Arg} {gs : List Spec}
      (target : p.fns[k]? = some g)
      (hit : Covers p sites fid (extra p fid u) ⟨.Call dst (.Fn k) xs gs,site,span⟩)
      (later : Code p sites fid routes (prune (dst.toList ++ xs.flatMap claimed) u) none rest out) :
      Code p sites fid routes u none (⟨.Call dst (.Fn k) xs gs,site,span⟩::rest) out
  | repeatLoop {routes : Routes} {u stable test last out : Pairs} {l : Loop} {span : Span} {rest : Block} {flag : Bool}
      (initial : stable ⊆ u) (safe : reads l.cond = true)
      (head : Code p sites fid (([],[])::routes) stable none l.head test)
      (body : Code p sites fid ((stable,test)::routes) test none l.body last) (back : stable ⊆ last)
      (later : Code p sites fid routes test none rest out) :
      Code p sites fid routes u none
        (⟨.While l.head l.cond l.invariants l.decreases l.body flag,l.site,span⟩::rest) out
  | dispatch {routes : Routes} {u shared out : Pairs} {site : Nat} {span : Span}
      {o : Operand} {arms : List SwitchArm} {rest : Block}
      (residual : ∀ arm, arm ∈ arms → Pairs)
      (choices : ∀ arm, ∀ h : arm ∈ arms, Code p sites fid routes
        (prune (touched (.Switch o arms)) u) none arm.body (residual arm h))
      (agree : ∀ arm h, shared ⊆ residual arm h)
      (later : Code p sites fid routes shared none rest out) :
      Code p sites fid routes u none (⟨.Switch o arms,site,span⟩::rest) out
  | stop {routes : Routes} {u : Pairs} {depth site : Nat} {span : Span} {rest : Block}
      (ok : allows routes depth true u = true) :
      Code p sites fid routes u none (⟨.Break depth,site,span⟩::rest) u
  | again {routes : Routes} {u : Pairs} {depth site : Nat} {span : Span} {rest : Block}
      (ok : allows routes depth false u = true) :
      Code p sites fid routes u none (⟨.Continue depth,site,span⟩::rest) u
  | ret {routes : Routes} {u : Pairs} {site : Nat} {span : Span} {o : Option Operand} {rest : Block} :
      Code p sites fid routes u none (⟨.Return o,site,span⟩::rest) []

def All (p : Program) (sites : List Site) : Prop :=
  ∀ i f body, p.fns[i]? = some f → f.body = some body → ∃ out, Code p sites i [] [] none body out

end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
