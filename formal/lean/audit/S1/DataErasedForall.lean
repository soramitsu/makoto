import DataErasedArbitrary

/-! Universal assertions may contain local assertions. Their hypotheses
    stay inside the quantified proof. Only the closed implication escapes. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Universal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def claim (σ : Sym) (S : Scope) (site : Nat) (t : Term) : Obligation :=
  ⟨some site,.assertion,σ.binders ++ S.opened,S.facts,t⟩

def justify (p : Program) (σ : Sym) (site : Nat) (E : Env) (t : Term) :
    List GhostStmt → Scope → Option (List Obligation)
  | [],S => some [claim σ S site t]
  | ⟨.Assert a _,j,_⟩::rest,S => do
    let ds ← defined p E S a
    let u ← render p E true a
    let more ← justify p σ site E t rest (S.assume [u])
    return σ.duties (some j) ds ++ claim σ S j u :: more
  | _::_,_ => none

def conclude (p : Program) (σ : Sym) (site : Nat) (a : Spec) (steps : List GhostStmt) : Check :=
  fun E S => do
    let ds ← defined p E S a
    let t ← render p E true a
    return σ.duties (some site) ds ++ (← justify p σ site E t steps S)

def guarded (p : Program) (σ : Sym) (site : Nat) (g : Option Spec)
    (a : Spec) (steps : List GhostStmt) : Check :=
  fun E S => do
    match g with
    | none => conclude p σ site a steps E S
    | some c =>
      let ds ← defined p E S c
      let t ← render p E true c
      return σ.duties (some site) ds ++ (← conclude p σ site a steps E (S.assume [t]))

def exportBody (p : Program) (g : Option Spec) (a : Spec) (E : Env) : Option Term := do
  let u ← render p E true a
  match g with
  | none => return u
  | some c => return (← render p E true c).imp u

def generate (p : Program) (σ : Sym) (site : Nat) (E : Env) (bs : List Binder)
    (g : Option Spec) (a : Spec) (steps : List GhostStmt) : Option (Term × List Obligation) := do
  guard (!bs.isEmpty)
  let gs ← opened p σ site (guarded p σ site g a steps) bs E σ.scope
  let t ← enclose p false bs E (exportBody p g a)
  return (t,gs)

variable [Meaning] {p : Program} {ρ : Valuation} {E : Env} {S : Scope} {v : View}
    {σ : Sym} {site : Nat} {total : Bool} {a : Spec} {g : Option Spec} {t : Term}
    {steps : List GhostStmt} {gs : List Obligation} {bs : List Binder}

def body (p : Program) (g : Option Spec) (a : Spec) (v : View) : Prop :=
  match g with
  | none => (mean p v a).yes
  | some c => (mean p v c).yes → (mean p v a).yes

theorem Ready.learn (h : Ready p ρ E S v) (yes : t.holds p ρ) : Ready p ρ E (S.assume [t]) v := by
  refine ⟨h.shown,h.fine,fun u mem => ?_⟩
  rcases List.mem_append.mp mem with prior|added
  · exact h.facts u prior
  · cases List.mem_singleton.mp added
    exact yes

theorem justified (h : Ready p ρ E S v) (ok : justify p σ site E t steps S = some gs)
    (sound : Sound p total gs) : t.holds p ρ := by
  induction steps generalizing S gs with
  | nil =>
    simp only [justify,Option.some.injEq] at ok
    subst gs
    exact sound _ (.head _) (.inr (by simp [claim])) ρ h.fine h.facts
  | cons step rest ih =>
    obtain ⟨k,j,sp⟩ := step
    cases k <;> simp only [justify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok <;> try contradiction
    obtain ⟨_,_,u,_,_,more,rfl⟩ := ok
    have got : u.holds p ρ := sound.right _ (.head _) (.inr (by simp [claim])) ρ h.fine h.facts
    exact ih (h.learn got) more fun x mem => sound.right x (.tail _ mem)

theorem concluded : Concludes p total (conclude p σ site a steps) (fun v => (mean p v a).yes) := by
  intro ρ E S v gs h ok sound
  simp only [conclude,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,t,eq,_,valid,rfl⟩ := ok
  have yes : t.holds p ρ ↔ (mean p v a).yes := renders a h.shown eq
  exact yes.mp (justified h valid sound.right)

theorem guardedConclusion : Concludes p total (guarded p σ site g a steps) (body p g a) := by
  intro ρ E S v gs h ok sound
  cases g with
  | none => exact concluded h ok sound
  | some c =>
    simp only [guarded,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,eq,_,valid,rfl⟩ := ok
    have yes : t.holds p ρ ↔ (mean p v c).yes := renders c h.shown eq
    exact fun hc => concluded (h.learn (yes.mpr hc)) valid sound.right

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

theorem generated (ok : generate p σ site E bs g a steps = some (t,gs))
    (sound : Sound p total gs) (fine : Typed p ρ) (facts : ∀ z ∈ σ.facts, z.holds p ρ) :
    t.holds p ρ := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Static.guarded,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,run,_,closed,rfl,rfl⟩ := ok
  let look := fun (x : Option Term) => (x.map (·.val p ρ)).getD Image.unit
  let view : View := ⟨fun l => look (E.cur[l]?).join,fun l => look (E.old[l]?).join,
    look E.result,fun j => look (E.bound.lookup j)⟩
  have shown : Shows p ρ E view := by
    constructor
    · intro i u eq; simp [view,look,eq]
    · intro i u eq; simp [view,look,eq]
    · intro u eq; simp [view,look,eq]
    · intro i u eq; simp [view,look,eq]
  have ready : Ready p ρ E σ.scope view := ⟨shown,fine,facts⟩
  have all := universal guardedConclusion bs ready run sound
  exact (encloses false bs shown exported closed).mpr all

#print axioms justified
#print axioms generated
end Makoto.S1.Raw.Full.Goal.Erased.Universal
