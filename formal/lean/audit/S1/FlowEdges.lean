import FlowRecursion

/-! An abrupt exit need not consume the fallthrough path of a sibling branch.
Breaks retain their depth and their place in traversal order. A continue
checks the invariant and variant of its actual target at the jump site. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total

structure Target where
  qs : List Formula
  rank : List Formula
  old : List Term

abbrev Stack := List Target

structure Paths where
  normal : Option Path
  breaks : List (Nat × Path)
  supply : Supply

abbrev Engine := Stack → Cursor → Option Paths

def Reach (p q : Path) := p.decls <+: q.decls ∧ Scoped q

def Ready (p : Path) (r : Paths) :=
  (∀ q, r.normal = some q → Reach p q) ∧ ∀ d q, (d,q) ∈ r.breaks → Reach p q

def FitsStack (k : Stack) (p : Path) := ∀ t ∈ k, ∀ v ∈ t.old, Within p.decls.length v

def Descent (k : Stack) (d : Nat) (t : State) (ρ : Env) :=
  ∃ fr, k[d]? = some fr ∧ clauses t none fr.qs ∧ rankDefined t fr.rank ∧
    Tuple.Less (rankValues t fr.rank) (fr.old.map (Term.val ρ))

def Outcome (f : Proc) (old : State) (p : Path) (ρ : Env) (k : Stack) (r : Paths) :
    Post State Int
  | t,.next => Typed f t ∧ Same f old t ∧ ∃ q σ, r.normal = some q ∧ Realizes q t σ ∧
      ∀ i, i < p.decls.length → ρ i = σ i
  | _,.ret v => post f old v
  | t,.brk d => Typed f t ∧ Same f old t ∧ ∃ q σ, (d,q) ∈ r.breaks ∧ Realizes q t σ ∧
      ∀ i, i < p.decls.length → ρ i = σ i
  | t,.cont d => Typed f t ∧ Same f old t ∧ Descent k d t ρ
  | _,_ => False

def Smaller (ds : Table) (id : Nat) (f : Proc) (old : State) :=
  ∀ t, pre f t → Tuple.Less (callHeight f t) (callHeight f old) →
    Triple ds (code ds id f f.body) t (returns (function ds id f) t)

structure Cert (ds : Table) (id : Nat) (f : Proc) (cmd : Stmt) (k : Stack) (p : Cursor)
    (r : Paths) : Prop where
  prior : Proved r.supply → Proved p.supply
  ready : Scoped p.path → Ready p.path r
  execute : ∀ {s old : State} {ρ : Env}, Proved r.supply → Scoped p.path → FitsStack k p.path →
    Typed f s → Same f old s → Realizes p.path s ρ → Smaller ds id f old →
    Triple ds (code ds id f cmd) s (Outcome f old p.path ρ k r)

def Sound (ds : Table) (id : Nat) (f : Proc) (cmd : Stmt) (e : Engine) :=
  ∀ {k p r}, e k p = some r → Cert ds id f cmd k p r


variable {ds : Table} {id : Nat} {f : Proc} {p q : Path} {ρ σ : Env} {k : Stack}
    {t old : State} {x : Flow Int} {r u : Paths}

theorem Descent.transport {d : Nat} (fits : FitsStack k p)
    (same : ∀ i, i < p.decls.length → ρ i = σ i) (h : Descent k d t σ) : Descent k d t ρ := by
  obtain ⟨fr,atD,inv,wd,lt⟩ := h
  refine ⟨fr,atD,inv,wd,?_⟩
  rw [rank_stable (fits _ (List.mem_of_getElem? atD)) same]
  exact lt

theorem forward (neq : x ≠ .next) (fits : FitsStack k p) (large : p.decls.length ≤ q.decls.length)
    (same : ∀ i, i < p.decls.length → ρ i = σ i)
    (inc : ∀ e ∈ r.breaks, e ∈ u.breaks) (h : Outcome f old q σ k r t x) :
    Outcome f old p ρ k u t x := by
  cases x with
  | next => contradiction
  | brk d =>
    obtain ⟨ty,frame,b,τ,mem,live,ext⟩ := h
    exact ⟨ty,frame,b,τ,inc _ mem,live,fun i hi =>
      (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  | cont d => exact ⟨h.1,h.2.1,Descent.transport fits same h.2.2⟩
  | _ => exact h

theorem lift_output {n : Option Path} {w : Supply} (out : Output f old p ρ n t x) :
    Outcome f old p ρ k ⟨n,[],w⟩ t x := by
  cases x with
  | next => exact out
  | ret => exact out.2
  | _ => cases out

end Makoto.S1.Bridge.Extended
