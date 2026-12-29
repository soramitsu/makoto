import DataErasedSnapshot

/-! A local assertion proof may match on an executable option slot
    and name its payload in the first arm. The recovered witness stays
    under that arm's test. Only the assertion escapes the proof. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Named
open Schema Universal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Split where
  subject : Spec
  name : Binder
  other : Bool
  yes : List GhostStmt
  no : List GhostStmt

def parse : List GhostStmt → Option Split
  | [⟨.Match sub [x,y],_,_⟩] => do
    let .Some (some b) := x.pattern | none
    let flag ← match y.pattern with
      | .Wildcard => some true
      | .None => some false
      | _ => none
    return ⟨sub,b,flag,x.steps,y.steps⟩
  | _ => none

def hit (a : Term) := (Term.isSome a).eq .yes

def miss (a : Term) (other : Bool) := if other then (hit a).not else (Term.isSome a).eq .no

def store (a : Term) (other : Bool) (xs ys : List Term) :=
  .bin .or (hit a) (miss a other) :: (xs.map (hit a).imp ++ ys.map (miss a other).imp)

def equation (S : Scope) (a : Term) (ty : Ty) :=
  a.eq (.node (.Option ty) .some (.cons (S.next ty) .nil))

def arm (p : Program) (σ : Sym) (E : Env) (steps : List GhostStmt) (S : Scope) :=
  gather p (Universal.descend p (nesting steps)) σ E steps S

def emit (p : Program) (σ : Sym) (E : Env) (site : Nat) (t a : Term)
    (input : Split) : Option (List Obligation) := do
  let S := σ.scope
  let b := input.name
  guard (Universal.fresh E (S.assume [hit a]))
  guard (a.low S.base && t.low S.base)
  let ws ← wf p b.ty (S.next b.ty)
  let added := equation S a b.ty :: ws
  let x ← arm p σ (E.bind b.id (S.next b.ty)) input.yes
    ((S.assume [hit a]).open b.id b.name b.ty added)
  let y ← arm p σ E input.no (S.assume [miss a input.other])
  let out := S.open b.id b.name b.ty (store a input.other (added ++ x.facts) y.facts)
  return x.goals ++ y.goals ++ [claim σ out site t]

def check (p : Program) (f : Func) (σ : Sym) (E : Env) (site : Nat) (t : Term)
    (input : Split) : Option (List Obligation) := do
  let .Local l := input.subject.kind | none
  let d ← f.locals[l]?
  let a ← render p E false input.subject
  guard (input.subject.ty = .Option input.name.ty ∧ d.ty = input.subject.ty)
  guard ((σ.cur[l]?).join = some a ∧ input.name.range.isNone = true)
  emit p σ E site t a input

variable [Meaning] {p : Program} {f : Func} {σ : Sym} {ρ : Valuation} {E : Env}
    {s : Store} {ℓ : Nat → Nat} {a t : Term} {other : Bool} {xs ys : List Term}
    {input : Split} {site : Nat} {gs : List Obligation} {total : Bool}

theorem guarded (test : (hit a).holds p ρ ∨ (miss a other).holds p ρ)
    (left : (hit a).holds p ρ → ∀ u ∈ xs, u.holds p ρ)
    (right : (miss a other).holds p ρ → ∀ u ∈ ys, u.holds p ρ) :
    ∀ u ∈ store a other xs ys, u.holds p ρ := by
  intro u mem
  rcases List.mem_cons.mp mem with rfl|more
  · rw [Term.holdsOr]
    exact test
  rcases List.mem_append.mp more with yes|no
  · obtain ⟨v,seen,rfl⟩ := List.mem_map.mp yes
    rw [Term.imp,Term.holdsImp]
    exact fun h => left h v seen
  · obtain ⟨v,seen,rfl⟩ := List.mem_map.mp no
    rw [Term.imp,Term.holdsImp]
    exact fun h => right h v seen

theorem absent (eq : a.val p ρ = .node .none []) :
    ¬ (hit a).holds p ρ ∧ (miss a other).holds p ρ := by
  cases other <;> simp [hit,miss,Term.valIsSome,eq]

theorem present {value : Image} (eq : a.val p ρ = .node .some [value]) :
    (hit a).holds p ρ ∧ ¬ (miss a other).holds p ρ := by
  cases other <;> simp [hit,miss,Term.valIsSome,eq]

theorem emitted (fit : Fit p true (.Option input.name.ty) (a.val p ρ))
    (ok : emit p σ E site t a input = some gs) (sound : Sound p total gs)
    (h : Holds p f ℓ ρ σ s) : t.holds p ρ := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,fresh',_,⟨low,old⟩,ws,wf',x,left,y,right,rfl⟩ := ok
  obtain ⟨v,ready⟩ := representative (σ := σ) E h.fine h.facts
  let S := σ.scope
  let b := input.name
  let added := equation S a b.ty :: ws
  have finish {τ : Valuation} (agree : Agree S.base ρ τ) (typed : Typed p τ)
      (prev : ∀ u ∈ S.facts, u.holds p τ)
      (got : ∀ u ∈ store a input.other (added ++ x.facts) y.facts, u.holds p τ) :
      t.holds p ρ := by
    have facts := List.forall_mem_append.mpr ⟨prev,got⟩
    exact (Term.sameHolds old agree).mpr
      (sound.right _ (.head _) (.inr (by simp [claim])) τ typed facts)
  generalize val : a.val p ρ = value at fit
  cases fit with
  | none =>
    obtain ⟨no,yes⟩ := absent (other := input.other) val
    have tail := gathered (under := Universal.descend p (nesting input.no))
      (nested p _) (ready.learn yes) right sound.left.right
    exact finish .refl ready.fine ready.facts
      (guarded (.inr yes) (fun h => (no h).elim) (fun _ => tail))
  | @some _ value good =>
    let τ := Universal.assign ρ S b.ty value
    have agree : Agree S.base ρ τ := Agree.refl.fresh (Nat.le_refl _)
    have still : a.val p τ = .node .some [value] := (Term.sameVal low agree.symm).trans val
    obtain ⟨yes,no⟩ := present (other := input.other) still
    have eq : (equation S a b.ty).holds p τ := by
      simp [equation,still,τ,Universal.assign,Scope.next]
    have addedOk : ∀ t ∈ added, t.holds p τ := by
      exact List.forall_mem_cons.mpr ⟨eq,wfHolds wf' (by simp [Scope.next,Term.only])
        (by simpa [τ,Universal.assign,Scope.next,S,b] using good)⟩
    have now := (ready.learn (present (other := input.other) val).1).extend
      (i := b.id) (name := b.name) fresh' good.loose addedOk
    have next := gathered (under := Universal.descend p (nesting input.yes))
      (nested p _) now left sound.left.left
    exact finish agree now.fine
      (fun z mem => now.facts z (List.mem_append_left _ (List.mem_append_left _ mem)))
      (guarded (.inl yes) (fun _ => List.forall_mem_append.mpr ⟨addedOk,next⟩)
        (fun h => (no h).elim))

theorem checked (ok : check p f σ E site t input = some gs) (sound : Sound p total gs)
    (h : Holds p f ℓ ρ σ s) : t.holds p ρ := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i l _
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,decl,a,_,_,⟨ty,same⟩,_,⟨read,_⟩,made⟩ := ok
  obtain ⟨_,_,idx,_,fit,_⟩ := h.sim l a read
  rw [decl] at idx
  cases idx
  rw [same,ty] at fit
  exact emitted fit made sound h

#print axioms guarded
#print axioms emitted
#print axioms checked
end Makoto.S1.Raw.Full.Goal.Erased.Named
