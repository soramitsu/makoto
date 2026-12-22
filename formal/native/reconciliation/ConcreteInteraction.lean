import Std

/- Semantics at the external call boundary. A query includes the name,
   input values and the direct register observation. A reply includes
   any exception and the post-call registers. O includes the terminal
   outcome and the final observation. The world W can include private
   state, memory or the rest of a nondeterminism oracle. -/
namespace NiuePay.ConcreteInteraction
set_option autoImplicit false

variable {Q R O X Y W V : Type}

abbrev Body (Q R O X : Type) := X → O ⊕ (Q × (R → X))
abbrev Host (Q R W : Type) := W → Q → R × W

def replay [DecidableEq Q] (b : Body Q R O X) (x : X) : List (Q × R) → Option O
  | [] => match b x with
    | .inl o => some o
    | .inr _ => none
  | (q,r)::t => match b x with
    | .inl _ => none
    | .inr (a,k) => if a = q then replay b (k r) t else none

inductive Served (h : Host Q R W) : W → List (Q × R) → W → Prop where
  | nil (w) : Served h w [] w
  | call {w w' v q r t} : h w q = (r,w') → Served h w' t v → Served h w ((q,r)::t) v

inductive Runs (b : Body Q R O X) (h : Host Q R W) :
    X → W → List (Q × R) → O → W → Prop where
  | stop {x w o} : b x = .inl o → Runs b h x w [] o w
  | ask {x w q k r w' t o v} : b x = .inr (q,k) → h w q = (r,w') →
      Runs b h (k r) w' t o v → Runs b h x w ((q,r)::t) o v

variable {b : Body Q R O X} {c : Body Q R O Y} {h : Host Q R W} {g : Host Q R V}
    {x : X} {y : Y} {w z : W} {t : List (Q × R)} {o : O}

theorem splitRun [DecidableEq Q] (run : Runs b h x w t o z) :
    replay b x t = some o ∧ Served h w t z := by
  induction run with
  | stop done => exact ⟨by simp [replay,done], .nil _⟩
  | ask step reply _ ih => exact ⟨by simp [replay,step,ih.1], .call reply ih.2⟩

theorem realize [DecidableEq Q] (services : Served h w t z)
    (accepted : replay b x t = some o) : Runs b h x w t o z := by
  induction services generalizing x with
  | nil =>
    cases step : b x with
    | inl u =>
      simp [replay,step] at accepted
      subst u
      exact .stop step
    | inr req => simp [replay,step] at accepted
  | @call w w' v q r tail reply _ ih =>
    cases step : b x with
    | inl u => simp [replay,step] at accepted
    | inr req =>
      obtain ⟨a,k⟩ := req
      by_cases eq : a = q
      · subst a
        exact .ask step reply (ih (by simpa [replay,step] using accepted))
      · simp [replay,step,eq] at accepted

def HostRefinement (h : Host Q R W) (g : Host Q R V) (rel : W → V → Prop) :=
  ∀ w v, rel w v → ∀ q, (h w q).1 = (g v q).1 ∧ rel (h w q).2 (g v q).2

theorem liftTrace {rel : W → V → Prop} (law : HostRefinement h g rel)
    (services : Served h w t z) {v : V} (init : rel w v) :
    ∃ u, Served g v t u ∧ rel z u := by
  induction services generalizing v with
  | nil => exact ⟨_,.nil _,init⟩
  | @call w w' z q r t reply _ ih =>
    have ok := law w v init q
    rw [reply] at ok
    obtain ⟨u,tail,post⟩ := ih ok.2
    exact ⟨u,.call (by have eq : r = (g v q).1 := ok.1; rw [eq]) tail,post⟩

/-- A checked trace transfers the *same* execution through related
    stateful implementations of the observed helpers. -/
theorem transfer [DecidableEq Q] {rel : W → V → Prop} (law : HostRefinement h g rel)
    (compiled : Runs b h x w t o z) {v : V} (init : rel w v)
    (accepted : replay c y t = some o) : ∃ u, Runs c g y v t o u ∧ rel z u := by
  obtain ⟨u,served,post⟩ := liftTrace law (splitRun compiled).2 init
  exact ⟨u,realize served accepted,post⟩

theorem sameHost [DecidableEq Q] (compiled : Runs b h x w t o z)
    (accepted : replay c y t = some o) : Runs c h y w t o z :=
  realize (splitRun compiled).2 accepted

theorem unique (run : Runs b h x w t o z) {s p v} (other : Runs b h x w s p v) :
    t = s ∧ o = p ∧ z = v := by
  induction run generalizing s p v with
  | stop end1 =>
    cases other with
    | stop end2 => rw [end1] at end2; simp_all
    | ask step => rw [end1] at step; contradiction
  | ask step reply _ ih =>
    cases other with
    | stop stop => rw [step] at stop; contradiction
    | ask step' reply' tail =>
      rw [step] at step'
      cases step'
      rw [reply] at reply'
      cases reply'
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

/- Even without an a priori termination bound, equality after every
   possible finite history is equivalent to a local step simulation. -/
def observe (b : Body Q R O X) (x : X) : List R → O ⊕ Q
  | [] => match b x with
    | .inl u => .inl u
    | .inr (q,_) => .inr q
  | r::rs => match b x with
    | .inl u => .inl u
    | .inr (_,k) => observe b (k r) rs

def Agrees (b : Body Q R O X) (c : Body Q R O Y) (x : X) (y : Y) : Prop :=
  ∀ rs, observe b x rs = observe c y rs

def Matches (rel : X → Y → Prop) (b : Body Q R O X) (c : Body Q R O Y) : Prop :=
  ∀ x y, rel x y → match b x, c y with
    | .inl a, .inl d => a = d
    | .inr (p,k), .inr (q,j) => p = q ∧ ∀ r, rel (k r) (j r)
    | _,_ => False

theorem stepLaw (b : Body Q R O X) (c : Body Q R O Y) :
    Matches (Agrees b c) b c := by
  intro x y eq
  have first := eq []
  cases a : b x <;> cases d : c y <;> simp [observe,a,d] at first ⊢
  · exact first
  · refine ⟨first,?_⟩
    intro r rs
    simpa [observe,a,d] using eq (r::rs)

theorem allHistories {rel : X → Y → Prop} (law : Matches rel b c) (init : rel x y) :
    Agrees b c x y := by
  intro rs
  induction rs generalizing x y with
  | nil =>
    have pair := law x y init
    cases a : b x <;> cases d : c y <;> simp [observe,a,d] at pair ⊢
    · exact pair
    · exact pair.1
  | cons r rs ih =>
    have pair := law x y init
    cases a : b x <;> cases d : c y <;> simp [observe,a,d] at pair ⊢
    · exact pair
    · exact ih (pair.2 r)

theorem universal (agree : Agrees b c x y) (run : Runs b h x w t o z) :
    Runs c h y w t o z := by
  induction run generalizing y with
  | stop done =>
    have pair := stepLaw b c _ _ agree
    rw [done] at pair
    cases d : c y <;> simp_all [Runs.stop]
  | @ask x w q k r w' t o z step reply _ ih =>
    have pair := stepLaw b c _ _ agree
    rw [step] at pair
    cases d : c y with
    | inl => simp [d] at pair
    | inr a =>
      obtain ⟨q',k'⟩ := a
      rw [d] at pair
      change q = q' ∧ ∀ r, Agrees b c (k r) (k' r) at pair
      obtain ⟨rfl,cont⟩ := pair
      exact .ask d reply (ih (cont r))

#print axioms splitRun
#print axioms realize
#print axioms liftTrace
#print axioms transfer
#print axioms sameHost
#print axioms unique
#print axioms stepLaw
#print axioms allHistories
#print axioms universal
end NiuePay.ConcreteInteraction
