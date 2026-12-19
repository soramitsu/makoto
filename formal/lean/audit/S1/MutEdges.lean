import MutScope
import MutLeaf
import FlowExtended

/-! Each edge preserves the loan frame, including edges leaving several
loops. Only normal completion and breaks require a symbolic path at the
destination. A return establishes the contract at the return site. -/
namespace Makoto.S1.Mutable
open Bridge Emit

def Edge (f : Fn) (old : State) (p : Path) (ρ : Env) (k : Extended.Stack)
    (r : Extended.Paths) : Post State Int
  | t,.next => ∃ q σ, r.normal = some q ∧ Realizes q t σ ∧
      ∀ i, i < p.decls.length → ρ i = σ i
  | t,.ret v => post f old t v
  | t,.brk d => ∃ q σ, (d,q) ∈ r.breaks ∧ Realizes q t σ ∧
      ∀ i, i < p.decls.length → ρ i = σ i
  | t,.cont d => Extended.Descent k d t ρ
  | _,_ => False

def Result (f : Fn) (old : State) (p : Path) (ρ : Env) (k : Extended.Stack)
    (r : Extended.Paths) (mark : Nat → Bool) (s : State) : Post State Int :=
  fun t x => Emit.Frame f.base mark s t ∧ Frame f old t ∧ Edge f old p ρ k r t x

structure Verified (ds : Table) (id : Nat) (f : Fn) (entry : Scope) (cmd : Cmd)
    (k : Extended.Stack) (p : Cursor) (r : Extended.Paths) : Prop where
  prior : Proved r.supply → Proved p.supply
  ready : Scoped p.path → Extended.Ready p.path r
  execute : ∀ {s old : State} {ρ : Env}, Proved r.supply → Extended.FitsStack k p.path →
    Earlier ds id old → Context f old entry p s ρ →
    Local.Triple (program ds) (execute id f cmd) s (Result f old p.path ρ k r cmd.mark s)

def Sound (ds : Table) (id : Nat) (f : Fn) (entry : Scope) (cmd : Cmd) (e : Extended.Engine) :=
  ∀ {k p r}, e k p = some r → Verified ds id f entry cmd k p r

variable {f : Fn} {p q : Path} {ρ σ : Env} {k : Extended.Stack} {t old : State}
    {x : Flow Int} {r u : Extended.Paths}

theorem Edge.forward (neq : x ≠ .next) (fits : Extended.FitsStack k p)
    (large : p.decls.length ≤ q.decls.length)
    (same : ∀ i, i < p.decls.length → ρ i = σ i)
    (inc : ∀ e ∈ r.breaks, e ∈ u.breaks) (h : Edge f old q σ k r t x) :
    Edge f old p ρ k u t x := by
  cases x with
  | next => contradiction
  | brk d =>
    obtain ⟨b,τ,mem,live,ext⟩ := h
    exact ⟨b,τ,inc _ mem,live,fun i hi => (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  | cont d => exact Extended.Descent.transport fits same h
  | _ => exact h

theorem Edge.widen (fits : Extended.FitsStack k p) (large : p.decls.length ≤ q.decls.length)
    (same : ∀ i, i < p.decls.length → ρ i = σ i) (out : Edge f old q σ k r t x) :
    Edge f old p ρ k r t x := by
  by_cases nxt : x = .next
  · subst x
    obtain ⟨z,θ,mem,live,ext⟩ := out
    exact ⟨z,θ,mem,live,fun i hi => (same i hi).trans (ext i (Nat.lt_of_lt_of_le hi large))⟩
  exact Edge.forward nxt fits large same (fun _ m => m) out

end Makoto.S1.Mutable
