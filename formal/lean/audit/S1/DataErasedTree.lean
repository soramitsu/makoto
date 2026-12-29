import DataErasedJoined

/-! Inside a quantified proof, statements use the same opened binder
    context as the final assertion. Neither branch may export an
    unguarded fact. Instantiated lemma conclusions remain obligations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Universal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def localState (σ : Sym) (S : Scope) :=
  {σ with binders := σ.binders ++ S.opened, facts := S.facts}

def claim (σ : Sym) (S : Scope) (site : Nat) (t : Term) : Obligation :=
  ⟨some site,.assertion,σ.binders ++ S.opened,S.facts,t⟩

abbrev Recur := Sym → Nat → Env → List Binder → Option Spec → Spec → List GhostStmt →
  Option (Term × List Obligation)

def Reliable [Meaning] (p : Program) (under : Recur) : Prop :=
  ∀ {σ site E bs g a steps t gs total ρ},
    under σ site E bs g a steps = some (t,gs) →
    Sound p total gs → Typed p ρ → (∀ z ∈ σ.facts, z.holds p ρ) → t.holds p ρ

def gather (p : Program) (under : Recur) (σ : Sym) (E : Env) : List GhostStmt → Scope → Option Added
  | [],_ => some ⟨[],[]⟩
  | ⟨.Assert a _,j,_⟩::rest,S => do
    let ds ← defined p E S a
    let u ← render p E true a
    let more ← gather p under σ E rest (S.assume [u])
    return Added.append ⟨[u],σ.duties (some j) ds ++ [claim σ S j u]⟩ more
  | ⟨.LemmaCall i args,j,_⟩::rest,S => do
    let state := localState σ S
    let (checks,facts) ← instantiateLemma p E state j i args
    let more ← gather p under σ E rest (S.assume facts)
    return Added.append ⟨facts,checks ++ facts.map (state.raise j .lemmaLaw)⟩ more
  | ⟨.If c a b,j,_⟩::rest,S => do
    let ds ← defined p E S c
    let t ← render p E true c
    let left ← gather p under σ E a (S.assume [t])
    let right ← gather p under σ E b (S.assume [t.not])
    let facts := merge t left right
    let more ← gather p under σ E rest (S.assume facts)
    return Added.append ⟨facts,σ.duties (some j) ds ++ left.goals ++ right.goals⟩ more
  | ⟨.AssertBy a steps,j,_⟩::rest,S => do
    let ds ← defined p E S a
    let inner ← gather p under σ E steps S
    let t ← render p E true a
    let more ← gather p under σ E rest (S.assume [t])
    return Added.append ⟨[t],σ.duties (some j) ds ++ inner.goals ++
      [claim σ (S.assume inner.facts) j t]⟩ more
  | ⟨.AssertForall bs g a steps,j,_⟩::rest,S => do
    let (t,gs) ← under (localState σ S) j E bs g a steps
    let more ← gather p under σ E rest (S.assume [t])
    return Added.append ⟨[t],gs⟩ more
  | _::_,_ => none

variable [Meaning] {p : Program} {ρ : Valuation} {E : Env} {S : Scope} {v : View}
    {σ : Sym} {total : Bool} {steps : List GhostStmt} {d : Added}

theorem Ready.join (h : Ready p ρ E S v) {ts : List Term}
    (good : ∀ t ∈ ts, t.holds p ρ) : Ready p ρ E (S.assume ts) v := by
  refine ⟨h.shown,h.fine,fun t mem => ?_⟩
  rcases List.mem_append.mp mem with old|new
  · exact h.facts t old
  exact good t new

theorem Ready.learn (h : Ready p ρ E S v) {t : Term} (yes : t.holds p ρ) :
    Ready p ρ E (S.assume [t]) v := h.join (by simpa using yes)

theorem gathered {under : Recur} (calls : Reliable p under)
    (h : Ready p ρ E S v) (ok : gather p under σ E steps S = some d)
    (sound : Sound p total d.goals) : ∀ u ∈ d.facts, u.holds p ρ := by
  induction steps,S using gather.induct σ generalizing d with
  | case1 =>
    simp only [gather,Option.some.injEq] at ok
    subst d
    simp
  | case2 _ _ j _ _ S rest =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,u,_,last,more,rfl⟩ := ok
    have got : u.holds p ρ := sound.left.right _ (.head _) (.inr (by simp [claim])) ρ h.fine h.facts
    simpa [Added.append,got] using rest u (h.learn got) more sound.right
  | case3 _ _ j _ _ S rest =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨_,ts⟩,_,last,more,rfl⟩ := ok
    have got : ∀ t ∈ ts, t.holds p ρ := by
      intro t mem
      exact sound.left.right _ (List.mem_map_of_mem (f := (localState σ S).raise j .lemmaLaw) mem)
        (.inr (by simp [Sym.raise])) ρ h.fine h.facts
    exact List.forall_mem_append.mpr ⟨got,rest ts (h.join got) more sound.right⟩
  | case4 _ _ _ _ _ _ S yes no rest =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,_,a,left,b,right,last,more,rfl⟩ := ok
    have got := joined (test := t) (yes := a) (no := b)
      (fun hit => yes t (h.learn hit) left sound.left.left.right)
      (fun hit => no t (h.learn hit) right sound.left.right)
    exact List.forall_mem_append.mpr ⟨got,rest t a b (h.join got) more sound.right⟩
  | case5 _ _ j _ _ S inner rest =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,a,done,t,_,last,more,rfl⟩ := ok
    have inside := h.join (inner h done sound.left.left.right)
    have got : t.holds p ρ := sound.left.right _ (.head _) (.inr (by simp [claim])) ρ inside.fine inside.facts
    simpa [Added.append,got] using rest t (h.learn got) more sound.right
  | case6 _ _ _ _ _ _ _ S rest =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨t,gs⟩,made,last,more,rfl⟩ := ok
    have got : t.holds p ρ := calls made sound.left h.fine h.facts
    simpa [Added.append,got] using rest t (h.learn got) more sound.right
  | case7 => simp [gather] at ok

#print axioms gathered
end Makoto.S1.Raw.Full.Goal.Erased.Universal
