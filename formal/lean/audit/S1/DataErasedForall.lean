import DataErasedTree

/-! Universal assertions may contain local assertions, branches and
    checked lemma applications or nested universal assertions.
    Only the closed implication escapes. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Universal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def justify (p : Program) (under : Recur) (σ : Sym) (site : Nat) (E : Env) (t : Term)
    (steps : List GhostStmt) (S : Scope) : Option (List Obligation) := do
  let d ← gather p under σ E steps S
  return d.goals ++ [claim σ (S.assume d.facts) site t]

def conclude (p : Program) (under : Recur) (σ : Sym) (site : Nat)
    (a : Spec) (steps : List GhostStmt) : Check :=
  fun E S => do
    let ds ← defined p E S a
    let t ← render p E true a
    return σ.duties (some site) ds ++ (← justify p under σ site E t steps S)

def guarded (p : Program) (under : Recur) (σ : Sym) (site : Nat) (g : Option Spec)
    (a : Spec) (steps : List GhostStmt) : Check :=
  fun E S => do
    match g with
    | none => conclude p under σ site a steps E S
    | some c =>
      let ds ← defined p E S c
      let t ← render p E true c
      return σ.duties (some site) ds ++ (← conclude p under σ site a steps E (S.assume [t]))

def exportBody (p : Program) (g : Option Spec) (a : Spec) (E : Env) : Option Term := do
  let u ← render p E true a
  match g with
  | none => return u
  | some c => return (← render p E true c).imp u

def layer (p : Program) (under : Recur) (σ : Sym) (site : Nat) (E : Env) (bs : List Binder)
    (g : Option Spec) (a : Spec) (steps : List GhostStmt) : Option (Term × List Obligation) := do
  guard (!bs.isEmpty)
  let gs ← opened p σ site (guarded p under σ site g a steps) bs E σ.scope
  let t ← enclose p false bs E (exportBody p g a)
  return (t,gs)

variable [Meaning] {p : Program} {under : Recur} {ρ : Valuation} {E : Env} {S : Scope} {v : View}
    {σ : Sym} {site : Nat} {total : Bool} {a : Spec} {g : Option Spec} {t : Term}
    {steps : List GhostStmt} {gs : List Obligation} {bs : List Binder}

def body (p : Program) (g : Option Spec) (a : Spec) (v : View) : Prop :=
  match g with
  | none => (mean p v a).yes
  | some c => (mean p v c).yes → (mean p v a).yes

theorem justified (calls : Reliable p under) (h : Ready p ρ E S v)
    (ok : justify p under σ site E t steps S = some gs) (sound : Sound p total gs) :
    t.holds p ρ := by
  simp only [justify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨d,made,rfl⟩ := ok
  have done := h.join (gathered calls h made sound.left)
  exact sound.right _ (.head _) (.inr (by simp [claim])) ρ done.fine done.facts

theorem concluded (calls : Reliable p under) :
    Concludes p total (conclude p under σ site a steps) (fun v => (mean p v a).yes) := by
  intro ρ E S v gs h ok sound
  simp only [conclude,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,t,eq,_,valid,rfl⟩ := ok
  have yes : t.holds p ρ ↔ (mean p v a).yes := renders a h.shown eq
  exact yes.mp (justified calls h valid sound.right)

theorem guardedConclusion (calls : Reliable p under) :
    Concludes p total (guarded p under σ site g a steps) (body p g a) := by
  intro ρ E S v gs h ok sound
  cases g with
  | none => exact concluded calls h ok sound
  | some c =>
    simp only [guarded,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,eq,_,valid,rfl⟩ := ok
    have yes : t.holds p ρ ↔ (mean p v c).yes := renders c h.shown eq
    exact fun hc => concluded calls (h.learn (yes.mpr hc)) valid sound.right

theorem exported : Owes p (exportBody p g a) (body p g a) := by
  intro ρ E v t shown ok
  cases g <;> simp only [exportBody,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,body] at ok ⊢
  · obtain ⟨_,eq,rfl⟩ := ok
    exact renders a shown eq
  · rename_i c
    obtain ⟨u,eq,x,guarded,rfl⟩ := ok
    have left : x.holds p ρ ↔ (mean p v c).yes := renders c shown guarded
    have right : u.holds p ρ ↔ (mean p v a).yes := renders a shown eq
    rw [Term.imp,Term.holdsImp,left,right]

/-- Interpret the current terms pointwise. This view lets a fresh binder
    extend the proof context independently of the executable store. -/
theorem representative (E : Env) (fine : Typed p ρ) (facts : ∀ z ∈ σ.facts, z.holds p ρ) :
    ∃ v, Ready p ρ E σ.scope v := by
  let look := fun (x : Option Term) => (x.map (·.val p ρ)).getD Image.unit
  let view : View := ⟨fun l => look (E.cur[l]?).join,fun l => look (E.old[l]?).join,
    look E.result,fun j => look (E.bound.lookup j)⟩
  have shown : Shows p ρ E view := by
    constructor
    · intro i u eq; simp [view,look,eq]
    · intro i u eq; simp [view,look,eq]
    · intro u eq; simp [view,look,eq]
    · intro i u eq; simp [view,look,eq]
  exact ⟨view,shown,fine,facts⟩

theorem layerSound (calls : Reliable p under) : Reliable p (layer p under) := by
  intro σ site E bs g a steps t gs total ρ ok sound fine facts
  simp only [layer,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Static.guarded,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,run,_,closed,rfl,rfl⟩ := ok
  obtain ⟨v,ready⟩ := representative (σ := σ) E fine facts
  have all := universal (guardedConclusion calls) bs ready run sound
  exact (encloses false bs ready.shown exported closed).mpr all

/-- Count the maximum number of enclosed assertions down a branch.
    Ordinary block length consumes no part of this measure. -/
def nesting : List GhostStmt → Nat
  | [] => 0
  | ⟨.AssertForall _ _ _ steps,_,_⟩::rest => max (nesting steps + 1) (nesting rest)
  | ⟨.If _ yes no,_,_⟩::rest => max (max (nesting yes) (nesting no)) (nesting rest)
  | ⟨.AssertBy _ steps,_,_⟩::rest => max (nesting steps) (nesting rest)
  | _::rest => nesting rest

def descend (p : Program) : Nat → Recur
  | 0 => fun _ _ _ _ _ _ _ => none
  | k+1 => layer p (descend p k)

def generate (p : Program) (σ : Sym) (site : Nat) (E : Env) (bs : List Binder)
    (g : Option Spec) (a : Spec) (steps : List GhostStmt) : Option (Term × List Obligation) :=
  descend p (nesting steps + 1) σ site E bs g a steps

theorem nested (p : Program) (k : Nat) : Reliable p (descend p k) := by
  induction k with
  | zero =>
    intro σ site E bs g a steps t gs total ρ ok
    simp [descend] at ok
  | succ k ih => exact layerSound ih

theorem generated (ok : generate p σ site E bs g a steps = some (t,gs))
    (sound : Sound p total gs) (fine : Typed p ρ) (facts : ∀ z ∈ σ.facts, z.holds p ρ) :
    t.holds p ρ := nested p (nesting steps + 1) ok sound fine facts

#print axioms representative
#print axioms layerSound
#print axioms nested
#print axioms justified
#print axioms generated
end Makoto.S1.Raw.Full.Goal.Erased.Universal
