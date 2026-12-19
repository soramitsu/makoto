import MutStore
import MutCall

/-! A modular execution proof for mutable statements. Each statement
preserves live registers and reports every slot it can change. A call
includes its writebacks even when it has no return destination. -/
namespace Makoto.S1.Mutable
open Bridge Emit Owned

def Step.mark (i : Nat) : Step → Bool
  | .put _ d _ | .binary _ d .. | .cmp _ d .. => i == d
  | .check .. => false
  | .call _ dst _ args => decide (i ∈ (links args dst).map Prod.fst)

def Cmd.mark : Cmd → Nat → Bool
  | .skip, _ | .ret .., _ | .brk .., _ | .cont .., _ => false
  | .atom a, i => a.mark i
  | .seq a b, i | .branch _ _ a b, i | .loop _ a _ _ _ b, i => a.mark i || b.mark i

def emit (ds : Table) (id : Nat) (f : Fn) : Step → Scope → Cursor → Option Cursor
  | .put _ dst a => fun _ => put f dst a
  | .binary site dst op a b => fun _ => binary f site dst op a b
  | .cmp _ dst op a b => fun _ => comparison f dst op a b
  | .check site q => fun _ => assertion f site q
  | .call site dst j args => call ds id f site dst j args

def leaf (ds : Table) (id : Nat) (f : Fn) (a : Step) (entry : Scope) (p : Cursor) :
    Option Cursor := do
  let q ← emit ds id f a entry p
  if p.path.decls.length ≤ q.path.decls.length then some q else none

def Earlier (ds : Table) (id : Nat) (old : State) :=
  ∀ j t, (program ds).order.less (j,t) (id,old) → ((program ds).lookup j).pre t →
    Local.Triple (program ds) ((program ds).lookup j).body t (returns ((program ds).lookup j) t)

def Progress (f : Fn) (old : State) (entry : Scope) (p q : Cursor) (ρ : Env) (t : State) :=
  ∃ σ, Context f old entry q t σ ∧ Fresh p q ρ σ

def Outcome (f : Fn) (old : State) (entry : Scope) (p q : Cursor) (ρ : Env)
    (mark : Nat → Bool) (s : State) : Post State Int := fun t x =>
  x = .next ∧ Emit.Frame f.base mark s t ∧ Progress f old entry p q ρ t

def Works (ds : Table) (id : Nat) (f : Fn) (entry : Scope) (c : Cmd) (p q : Cursor) :=
  Proved p.supply ∧ ∀ {old s ρ}, Earlier ds id old → Context f old entry p s ρ →
    Local.Triple (program ds) (execute id f c) s (Outcome f old entry p q ρ c.mark s)

variable {ds : Table} {id site dst j : Nat} {f : Fn} {p q : Cursor} {a : Step}
    {old s : State} {entry : Scope} {ρ : Env} {Q : Post State Int}

theorem emit_sound (member : ds[id]? = some (.proc f)) (a : Step) :
    Models ds id f a (emit ds id f a) := by
  cases a with
  | put => exact put_sound
  | binary => exact binary_sound
  | cmp => exact comparison_sound
  | check => exact assertion_sound
  | call => exact call_sound member

theorem total (ds : Table) (id : Nat) : ((program ds).lookup id).total = true := by
  simp only [program]
  split <;> rfl

private theorem call_triple {enter : State → State} {resume : State → State → Int → State}
    (prior : Earlier ds id old)
    (ok : wp (program ds) (id,old) (.call j enter resume) Q s) :
    Local.Triple (program ds) (.call j enter resume) s Q := by
  rw [wp] at ok
  have child := prior j _ (ok.2.1 (total ds id)).2 ok.1
  refine ⟨.call child.1,?_⟩
  intro t x g exec
  cases exec with
  | cut => exact ⟨trivial,.inl rfl⟩
  | call run =>
    obtain ⟨held,out⟩ := child.2 _ _ _ run
    exact ⟨held,.inr (ok.2.2 _ _ (out.resolve_left (by simp)))⟩
  | @propagate _ _ x _ _ _ _ run notReturn =>
    obtain ⟨held,out⟩ := child.2 _ _ _ run
    refine ⟨held,.inl ?_⟩
    rcases out with rfl | result
    · rfl
    · cases x with
      | ret v => exact False.elim (notReturn v rfl)
      | _ => contradiction

private theorem store_effect {test : State → Bool} {value : State → Int}
    (ok : wp (program ds) (id,old) (store id site dst test value)
      (fun t x => x = .next ∧ Progress f old entry p q ρ t) s) :
    wp (program ds) (id,old) (store id site dst test value)
      (Outcome f old entry p q ρ (fun i => i == dst) s) s := by
  simp only [store,enabled,wp] at ok ⊢
  refine ⟨fun ready => ⟨(ok.1 ready).1,?_⟩,ok.2⟩
  intro t step
  obtain ⟨_,progress⟩ := (ok.1 ready).2 t step
  refine ⟨rfl,⟨?_,?_,fun _ => progress.choose_spec.1.frame.typed⟩,progress⟩
  · intro i diff
    have eq : t = Bridge.set s dst (value s) := by simpa [Op.checked] using step.symm
    apply Classical.byContradiction
    intro off
    have ne : i ≠ dst := fun h => off (by simp [h])
    exact diff (by simp [eq,Bridge.set,ne])
  · intro i hit
    have eq : t = Bridge.set s dst (value s) := by simpa [Op.checked] using step.symm
    by_cases h : i = dst <;> simp [eq,Bridge.set,h,hit]

theorem leaf_sound (member : ds[id]? = some (.proc f))
    (done : leaf ds id f a entry p = some q) (ok : Proved q.supply) :
    Works ds id f entry (.atom a) p q := by
  obtain ⟨r,compiled,result⟩ := Option.bind_eq_some_iff.mp done
  change (if p.path.decls.length ≤ r.path.decls.length then some r else none) = some q at result
  split at result
  case isFalse => contradiction
  rename_i big
  cases result
  obtain ⟨before,proof⟩ := emit_sound member a compiled ok
  refine ⟨before,?_⟩
  intro old s ρ prior ctx
  have one := proof (Q := fun t x => x = .next ∧ Progress f old entry p q ρ t)
    ctx (fun _ σ h same => ⟨rfl,σ,h,big,same⟩)
  cases a with
  | put | binary | cmp =>
    exact Local.primitive (caller := (id,old)) rfl (store_effect one)
  | check =>
    apply Local.primitive (caller := (id,old)) rfl
    rw [execute,code,wp]
    exact ⟨one.1,rfl,Emit.Frame.refl,one.2.2⟩
  | call site dst j args =>
    rw [execute,code,enabled]
    rw [code,enabled,wp] at one
    apply Local.branch
    · intro ready
      have spec := one.1 ready
      rw [wp] at spec
      apply call_triple prior
      rw [wp]
      refine ⟨spec.1,spec.2.1,?_⟩
      intro out v returned
      obtain ⟨live,written⟩ := call_effect member compiled ready returned
      have result := (spec.2.2 out v returned).2
      exact ⟨rfl,⟨fun i changed => decide_eq_true (written i changed),live,
        fun _ => result.choose_spec.1.frame.typed⟩,result⟩
    · intro failure
      exact False.elim (one.2 failure)

end Makoto.S1.Mutable
