import DataErasedLocals

/-! Executable ghost blocks without local bindings. Each branch gets
    its own facts, and only guarded implications escape the join.
    A lemma call emits every instantiated conclusion as a separate
    obligation. Local and quantified proofs export only their conclusions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def one (p : Program) (f : Func) (entry : List (Option Term)) (go : Walk)
    (σ : Sym) (site : Nat) (kind : GhostKind) : Option Added := do
  let env := Binding.environment f entry σ
  match kind with
  | .Assert prop _ =>
    let ds ← defined p env σ.scope prop
    let t ← render p env true prop
    return ⟨[t],σ.duties (some site) ds ++ [σ.raise site .assertion t]⟩
  | .LemmaCall i args =>
    let (checks,facts) ← instantiateLemma p env σ site i args
    return ⟨facts,checks ++ facts.map (σ.raise site .lemmaLaw)⟩
  | .If cond yes no =>
    let ds ← defined p env σ.scope cond
    let test ← render p env true cond
    let left ← go (σ.assume test) yes
    let right ← go (σ.assume test.not) no
    return ⟨merge test left right,σ.duties (some site) ds ++ left.goals ++ right.goals⟩
  | .AssertBy prop steps =>
    let ds ← defined p env σ.scope prop
    let t ← render p env true prop
    let gs ← Scoped.prove p f entry go site t steps σ
    return ⟨[t],σ.duties (some site) ds ++ gs⟩
  | .AssertForall bs g a steps =>
    let (t,gs) ← Universal.generate p σ site env bs g a steps
    return ⟨[t],gs⟩
  | .Match subject branches =>
    let ds ← defined p env σ.scope subject
    let a ← render p env false subject
    let (tests,inside) ← Choice.arms p f subject a go σ branches []
    return ⟨Term.anyOf tests :: inside.facts,σ.duties (some site) ds ++ inside.goals⟩
  | _ => none

def many (p : Program) (f : Func) (entry : List (Option Term)) : Nat → Walk
  | _,_,[] => some ⟨[],[]⟩
  | 0,_,_::_ => none
  | n+1,σ,⟨kind,site,_⟩::rest => do
    let first ← one p f entry (many p f entry n) σ site kind
    let tail ← many p f entry n (first.apply σ) rest
    return first.append tail

/-- A single instruction and hence a single executable tick. -/
def action (p : Program) (f : Func) (entry : List (Option Term)) (fuel site : Nat)
    (k : GhostKind) (c : Nat) (vers : List Nat) (σ : Sym) : Option Out := do
  guard (σ.low c)
  let v ← one p f entry (many p f entry fuel) σ site k
  return ⟨some (v.apply σ),[],v.goals,0,vers⟩

variable [Meaning] {p : Program} {f : Func} {entry : List (Option Term)}
    {σ : Sym} {ρ : Valuation} {s : Store} {ℓ : Nat → Nat} {d : Added}
    {site : Nat} {total : Bool} {k : GhostKind} {go : Walk}

theorem checked (ih : Proved p f go) (ok : one p f entry go σ site k = some d)
    (sound : Sound p total d.goals) (h : Holds p f ℓ ρ σ s) :
    ∀ t ∈ d.facts, t.holds p ρ := by
  unfold one at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  · obtain ⟨_,_,_,_,rfl⟩ := ok
    intro t mem
    cases List.mem_singleton.mp mem
    exact sound _ (List.mem_append_right _ (.head _)) (.inr (by simp [Sym.raise])) ρ h.fine h.facts
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := ok
    intro t mem
    exact sound _ (List.mem_append_right _ (List.mem_map_of_mem (f := σ.raise site .lemmaLaw) mem))
      (.inr (by simp [Sym.raise])) ρ h.fine h.facts
  · obtain ⟨_,_,_,_,_,a,_,b,rfl⟩ := ok
    exact joined (fun ht => ih a sound.left.right (h.learn ht))
      (fun ht => ih b sound.right (h.learn ht))
  · obtain ⟨_,_,_,_,_,inner,rfl⟩ := ok
    intro t mem
    cases List.mem_singleton.mp mem
    exact Scoped.proved ih inner sound.right h
  · obtain ⟨⟨_,_⟩,run,rfl⟩ := ok
    intro t mem
    cases List.mem_singleton.mp mem
    exact Universal.generated run sound h.fine h.facts
  · obtain ⟨_,_,_,_,⟨tests,inside⟩,run,rfl⟩ := ok
    obtain ⟨coverage,facts⟩ := Choice.covered ih run sound.right h
    exact List.forall_mem_cons.mpr ⟨anyHolds.mpr (by simpa using coverage),facts⟩

theorem valid (p : Program) (f : Func) (entry : List (Option Term)) (n : Nat) :
    Proved p f (many p f entry n) := by
  induction n with
  | zero =>
    intro σ code d total ℓ ρ s ok sound h
    cases code <;> simp [many] at ok
    subst d
    simp
  | succ n ih =>
    intro σ code d total ℓ ρ s ok sound h
    cases code with
    | nil =>
      simp only [many,Option.some.injEq] at ok
      subst d
      simp
    | cons step tail =>
      obtain ⟨kind,site,span⟩ := step
      simp only [many,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨first,okA,last,okB,rfl⟩ := ok
      have a := checked ih okA sound.left h
      have b := ih okB sound.right (add h a)
      intro t mem
      rcases List.mem_append.mp mem with left|right
      · exact a t left
      · exact b t right

#print axioms checked
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased
