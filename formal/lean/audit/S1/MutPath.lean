import MutCore

namespace Makoto.S1.Mutable
open Bridge Owned Emit

def Vars (m : Scope) (s : State) (ρ : Env) :=
  ∀ i t, m i = some t → s i = some (t.val ρ) ∧ wf (t.val ρ)

def Bound (m : Scope) (n : Nat) := ∀ i t, m i = some t → Within n t

structure Context (f : Fn) (old : State) (entry : Scope) (p : Cursor) (s : State) (ρ : Env) : Prop where
  frame : Frame f old s
  scope : Scoped p.path
  real : Realizes p.path s ρ
  saved : Vars entry old ρ
  bound : Bound entry p.path.decls.length

def Models (ds : Table) (id : Nat) (f : Fn) (cmd : Step) (emit : Scope → Cursor → Option Cursor) :=
  ∀ {entry : Scope} {p q : Cursor}, emit entry p = some q → Proved q.supply → Proved p.supply ∧
    ∀ {old s : State} {ρ : Env} {Q : Post State Int}, Context f old entry p s ρ →
      (∀ t σ, Context f old entry q t σ → (∀ i, i < p.path.decls.length → ρ i = σ i) → Q t .next) →
      wp (program ds) (id,old) (code id cmd) Q s

def wordArg : Arg → Bool
  | .flag _ => false
  | .num n => decide (wf n)
  | .reg _ => true

variable {f : Fn} {old s t : State} {entry m : Scope} {p q : Cursor} {ρ σ : Env} {n k : Nat}

theorem Vars.stable (h : Vars m s ρ) (b : Bound m n) (same : ∀ i, i < n → ρ i = σ i) :
    Vars m s σ := by
  intro i u ok
  rw [← (b i u ok).stable same]
  exact h i u ok

theorem Bound.mono (b : Bound m n) (le : n ≤ k) : Bound m k :=
  fun i u ok => (b i u ok).mono le

theorem Vars.paired (x : Vars entry old ρ) (y : Vars m s ρ) : Vars (pair entry m) (pair old s) ρ := by
  intro i u
  unfold pair
  split
  · exact y _ _
  · exact x _ _

theorem Bound.paired (x : Bound entry n) (y : Bound m n) : Bound (pair entry m) n := by
  intro i u
  unfold pair
  split
  · exact y _ _
  · exact x _ _

theorem Context.vars (h : Context f old entry p s ρ) : Vars p.path.vars s ρ :=
  fun i u ok => ⟨h.real.2.2 i u ok, h.frame.safe _ _ (h.real.2.2 i u ok)⟩

theorem Context.advance (h : Context f old entry p s ρ) (frame : Frame f old t)
    (scope : Scoped q.path) (real : Realizes q.path t σ)
    (big : p.path.decls.length ≤ q.path.decls.length)
    (ext : ∀ i, i < p.path.decls.length → ρ i = σ i) : Context f old entry q t σ :=
  ⟨frame,scope,real,h.saved.stable h.bound ext,h.bound.mono big⟩

theorem Context.word {a : Arg} {u : Term} (h : Context f old entry p s ρ)
    (safe : wordArg a = true) (ok : argument p.path a = some u) : wf (read s a) := by
  cases a with
  | flag => contradiction
  | num => exact of_decide_eq_true safe
  | reg i =>
    rw [← (argument_value h.real ok).2]
    exact (h.vars i u ok).2

theorem enabled_wp {id site : Nat} {ds : Table} {test : State → Bool}
    {next : Code State Int} {Q : Post State Int} (ok : test s = true)
    (done : wp (program ds) (id,old) next Q s) :
    wp (program ds) (id,old) (enabled id site test next) Q s := by
  rw [enabled,wp]
  exact ⟨fun _ => done,fun bad => by simp [ok] at bad⟩

end Makoto.S1.Mutable
