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

inductive Code (p : Program) (sites : List Site) (fid : Nat) :
    Pairs → Mark → Block → Pairs → Prop where
  | nil {u : Pairs} : Code p sites fid u none [] u
  | localOp {u out : Pairs} {x : Stmt} {rest : Block}
      (basic : localOnly x.kind = true)
      (later : Code p sites fid (prune (touched x.kind) u) none rest out) :
      Code p sites fid u none (x::rest) out
  | record {u out : Pairs} {i j h site : Nat} {span : Span} {positive : Bool} {rest : Block}
      (left : i ≠ h) (right : j ≠ h)
      (later : Code p sites fid (prune (touched (compare h i j positive)) u)
        (some (i,j,h,positive)) rest out) :
      Code p sites fid u none (⟨compare h i j positive,site,span⟩::rest) out
  | choose {u a b shared out : Pairs} {h site : Nat} {span : Span} {yes no rest : Block}
      (left : Code p sites fid u none yes a) (right : Code p sites fid u none no b)
      (agree : shared ⊆ a ∧ shared ⊆ b)
      (later : Code p sites fid shared none rest out) :
      Code p sites fid u none (⟨.If (.Copy h) yes no,site,span⟩::rest) out
  | split {u a b shared out : Pairs} {i j h site : Nat} {span : Span}
      {yes no rest : Block} {positive : Bool}
      (left : Code p sites fid (learnAt u i j positive) none yes a)
      (right : Code p sites fid (learnAt u i j (!positive)) none no b)
      (agree : shared ⊆ a ∧ shared ⊆ b)
      (later : Code p sites fid shared none rest out) :
      Code p sites fid u (some (i,j,h,positive)) (⟨.If (.Copy h) yes no,site,span⟩::rest) out
  | direct {u out : Pairs} {k site : Nat} {span : Span} {rest : Block} {g : Func}
      {dst : Option Nat} {xs : List Arg} {gs : List Spec}
      (target : p.fns[k]? = some g)
      (hit : Covers p sites fid (extra p fid u) ⟨.Call dst (.Fn k) xs gs,site,span⟩)
      (later : Code p sites fid (prune (dst.toList ++ xs.flatMap claimed) u) none rest out) :
      Code p sites fid u none (⟨.Call dst (.Fn k) xs gs,site,span⟩::rest) out
  | repeatLoop {u stable test last out : Pairs} {l : Loop} {span : Span} {rest : Block} {flag : Bool}
      (initial : stable ⊆ u) (safe : reads l.cond = true)
      (head : Code p sites fid stable none l.head test)
      (body : Code p sites fid test none l.body last) (back : stable ⊆ last)
      (later : Code p sites fid test none rest out) :
      Code p sites fid u none
        (⟨.While l.head l.cond l.invariants l.decreases l.body flag,l.site,span⟩::rest) out
  | ret {u : Pairs} {site : Nat} {span : Span} {o : Option Operand} {rest : Block} :
      Code p sites fid u none (⟨.Return o,site,span⟩::rest) []

def All (p : Program) (sites : List Site) : Prop :=
  ∀ i f body, p.fns[i]? = some f → f.body = some body → ∃ out, Code p sites i [] none body out

end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
