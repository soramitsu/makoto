import audit.NativeProof.RecursiveSchemaCalls

/-! The statement proved about the modelled walk (`Sound`). For a scoped term
the walk accepts from a state satisfying the invariants, every self-call in
the reachability relation `Reach` strictly decreases the measure, whatever
function interprets the recursive calls, and every input environment and
unknown-key assignment that satisfy the recorded facts extend to an assignment
under which the returned key denotes the value of the term. The extension
depends on the input; one assignment need not work for all. `Reach`
over-approximates evaluation (both infix operands, every quantified value,
every match arm and payload); it is not an execution trace. The evaluator is
arbitrary except for the laws of the constructors to which the walk gives a
meaning. -/
namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

def bindV (ρ : Nat → V) (id : Nat) (x : V) : Nat → V := fun i => if i = id then x else ρ i

def bindO (ρ : Nat → V) : Option Nat → V → Nat → V
  | none, _ => ρ
  | some id, x => bindV ρ id x

def bindW (S : Sem V) (ρ : Nat → V) (w : Option Nat) : Nat → V := bindO ρ w S.witness

def evs (f : Term → V) : Terms → List V
  | .nil => []
  | .cons t ts => f t :: evs f ts

/-- An evaluator receives the interpretation of the declaration itself and
the current binder values. -/
abbrev Eval (V : Type) := (List V → V) → (Nat → V) → Term → V

structure Laws (S : Sem V) (own : Name) (ev : Eval V) : Prop where
  var : ∀ go ρ id, ev go ρ (.var id) = ρ id
  int : ∀ go ρ n, ev go ρ (.int n) = S.intV n
  infixE : ∀ go ρ op a b, ev go ρ (.infixE op a b) = S.binop op (ev go ρ a) (ev go ρ b)
  not : ∀ go ρ a, ev go ρ (.not a) = S.notV (ev go ρ a)
  len : ∀ go ρ s, ev go ρ (.app (.const "Makoto.Seq.len") (.cons s .nil)) = S.lenV (ev go ρ s)
  get : ∀ go ρ s i,
    ev go ρ (.app (.const "Makoto.Seq.get") (.cons s (.cons i .nil))) = S.getV (ev go ρ s) (ev go ρ i)
  subrange : ∀ go ρ s a b,
    ev go ρ (.app (.const "Makoto.Seq.subrange") (.cons s (.cons a (.cons b .nil)))) =
      S.subV (ev go ρ s) (ev go ρ a) (ev go ρ b)
  self : ∀ go ρ args, ev go ρ (.app (.specFn own) args) = go (evs (ev go ρ) args)
  callee : ∀ go ρ n args, n ≠ own → ev go ρ (.app (.specFn n) args) = S.callee n (evs (ev go ρ) args)
  letE : ∀ go ρ b r body, ev go ρ (.letE b r body) = ev go (bindV ρ b (ev go ρ r)) body

mutual
/-- The recursive calls evaluation of a term can reach, with their argument
values. Both conditional arms are guarded by the actual guard value. Quantifier
and pattern bodies are reached for every value of their binder. An unapplied
reference to the declaration can be applied to anything. -/
inductive Reach (S : Sem V) (own : Name) (ev : Eval V) (go : List V → V) :
    (Nat → V) → Term → List V → Prop
  | self {ρ args} : Reach S own ev go ρ (.app (.specFn own) args) (evs (ev go ρ) args)
  | bare {ρ b} : Reach S own ev go ρ (.specFn own) b
  | args {ρ head args b} : ReachArgs S own ev go ρ args b → Reach S own ev go ρ (.app head args) b
  | head {ρ head args b} : (∀ n, head ≠ .specFn n) → Reach S own ev go ρ head b →
      Reach S own ev go ρ (.app head args) b
  | infixL {ρ op a y b} : Reach S own ev go ρ a b → Reach S own ev go ρ (.infixE op a y) b
  | infixR {ρ op a y b} : Reach S own ev go ρ y b → Reach S own ev go ρ (.infixE op a y) b
  | not {ρ a b} : Reach S own ev go ρ a b → Reach S own ev go ρ (.not a) b
  | op1 {ρ a b} : Reach S own ev go ρ a b → Reach S own ev go ρ (.opaque1 a) b
  | op2L {ρ a y b} : Reach S own ev go ρ a b → Reach S own ev go ρ (.opaque2 a y) b
  | op2R {ρ a y b} : Reach S own ev go ρ y b → Reach S own ev go ρ (.opaque2 a y) b
  | opN {ρ xs b} : ReachArgs S own ev go ρ xs b → Reach S own ev go ρ (.opaqueN xs) b
  | quant {ρ id body b} (x : V) : Reach S own ev go (bindV ρ id x) body b →
      Reach S own ev go ρ (.quant id body) b
  | letV {ρ id r body b} : Reach S own ev go ρ r b → Reach S own ev go ρ (.letE id r body) b
  | letB {ρ id r body b} : Reach S own ev go (bindV ρ id (ev go ρ r)) body b →
      Reach S own ev go ρ (.letE id r body) b
  | guard {ρ w g x y b} : Reach S own ev go ρ g b → Reach S own ev go ρ (.cond w g x y) b
  | yes {ρ w g x y b} : S.holds (ev go ρ g) → Reach S own ev go (bindW S ρ w) x b →
      Reach S own ev go ρ (.cond w g x y) b
  | no {ρ w g x y b} : ¬S.holds (ev go ρ g) → Reach S own ev go (bindW S ρ w) y b →
      Reach S own ev go ρ (.cond w g x y) b
  | scrut {ρ s arms b} : Reach S own ev go ρ s b → Reach S own ev go ρ (.matchE s arms) b
  | arm {ρ s arms b} : ReachArms S own ev go ρ arms b → Reach S own ev go ρ (.matchE s arms) b
inductive ReachArgs (S : Sem V) (own : Name) (ev : Eval V) (go : List V → V) :
    (Nat → V) → Terms → List V → Prop
  | here {ρ t ts b} : Reach S own ev go ρ t b → ReachArgs S own ev go ρ (.cons t ts) b
  | there {ρ t ts b} : ReachArgs S own ev go ρ ts b → ReachArgs S own ev go ρ (.cons t ts) b
inductive ReachArms (S : Sem V) (own : Name) (ev : Eval V) (go : List V → V) :
    (Nat → V) → Arms → List V → Prop
  | here {ρ binder t rest b} (x : V) : Reach S own ev go (bindO ρ binder x) t b →
      ReachArms S own ev go ρ (.cons binder t rest) b
  | there {ρ binder t rest b} : ReachArms S own ev go ρ rest b →
      ReachArms S own ev go ρ (.cons binder t rest) b
end

def Fresh (e v : List Nat) : Option Nat → Prop
  | none => True
  | some id => id ∉ e ∧ id ∉ v

def scopeVars (v : List Nat) : Option Nat → List Nat
  | none => v
  | some id => id :: v

mutual
/-- Scoping that the walk relies on but does not check itself: every variable
is bound, a quantifier or let binder is not an enclosing variable binder, and
a proof witness or pattern binder is fresh. `e` holds the let-bound and
parameter identifiers, `v` those read as variables. The walk itself rejects a
let or quantifier binder that is already let-bound or a parameter. -/
def Scoped : List Nat → List Nat → Term → Prop
  | e, v, .var id => id ∈ e ∨ id ∈ v
  | e, v, .app h args => Scoped e v h ∧ ScopedArgs e v args
  | e, v, .infixE _ a b => Scoped e v a ∧ Scoped e v b
  | e, v, .not a => Scoped e v a
  | e, v, .opaque1 a => Scoped e v a
  | e, v, .opaque2 a b => Scoped e v a ∧ Scoped e v b
  | e, v, .opaqueN xs => ScopedArgs e v xs
  | e, v, .quant b body => b ∉ v ∧ Scoped e (b :: v) body
  | e, v, .letE b r body => Scoped e v r ∧ b ∉ v ∧ Scoped (b :: e) v body
  | e, v, .cond w g x y => Scoped e v g ∧ Fresh e v w ∧ Scoped e (scopeVars v w) x ∧ Scoped e (scopeVars v w) y
  | e, v, .matchE s arms => Scoped e v s ∧ ScopedArms e v arms
  | _, _, _ => True
def ScopedArgs : List Nat → List Nat → Terms → Prop
  | _, _, .nil => True
  | e, v, .cons t ts => Scoped e v t ∧ ScopedArgs e v ts
def ScopedArms : List Nat → List Nat → Arms → Prop
  | _, _, .nil => True
  | e, v, .cons b t rest => Fresh e v b ∧ Scoped e (scopeVars v b) t ∧ ScopedArms e v rest
end

/-! Scope helpers. -/

theorem fresh_env {c : Ctx} {pids e v : List Nat} {st : State} (inv : Inv c pids e v st) {id : Nat}
    (h : id ∉ e) : st.env id = none := by
  cases hk : st.env id with
  | none => rfl
  | some k => exact absurd ((inv.envDom id).mp (by simp [hk])) h

theorem Holds.scope (S : Sem V) {c : Ctx} {pids e v : List Nat} {st : State} {ρ u : Nat → V}
    (inv : Inv c pids e v st) (hold : Holds S st ρ u) {w : Option Nat} (fresh : Fresh e v w) (x : V) :
    Holds S st (bindO ρ w x) u := by
  cases w with
  | none => exact hold
  | some id => exact hold.bind S inv id x fresh.2 (fresh_env inv fresh.1)

theorem pids_scope {pids e v : List Nat} (pv : ∀ p ∈ pids, p ∈ v) {w : Option Nat} (fresh : Fresh e v w)
    (ρ : Nat → V) (x : V) : pids.map (bindO ρ w x) = pids.map ρ := by
  cases w with
  | none => rfl
  | some id =>
    apply List.map_congr_left
    intro p hp
    have : p ≠ id := fun h => fresh.2 (h ▸ pv p hp)
    simp [bindO, bindV, this]

theorem pids_bind {pids v : List Nat} (pv : ∀ p ∈ pids, p ∈ v) {id : Nat} (fresh : id ∉ v)
    (ρ : Nat → V) (x : V) : pids.map (bindV ρ id x) = pids.map ρ := by
  apply List.map_congr_left
  intro p hp
  have : p ≠ id := fun h => fresh (h ▸ pv p hp)
  simp [bindV, this]

theorem Supp.scope (S : Sem V) {nodes : List Sym} {e v : List Nat} {k : Nat} (h : Supp nodes v k)
    {w : Option Nat} (fresh : Fresh e v w) (ρ u : Nat → V) (x : V) :
    RecursiveSchemas.mean S nodes (bindO ρ w x) u k = RecursiveSchemas.mean S nodes ρ u k := by
  cases w with
  | none => rfl
  | some id =>
    apply h.mean S
    intro i hi
    have : i ≠ id := fun h => fresh.2 (h ▸ hi)
    simp [bindO, bindV, this]

theorem Supp.bindMean (S : Sem V) {nodes : List Sym} {v : List Nat} {k : Nat} (h : Supp nodes v k)
    {id : Nat} (fresh : id ∉ v) (ρ u : Nat → V) (x : V) :
    RecursiveSchemas.mean S nodes (bindV ρ id x) u k = RecursiveSchemas.mean S nodes ρ u k := by
  apply h.mean S
  intro i hi
  have : i ≠ id := fun h => fresh (h ▸ hi)
  simp [bindV, this]

theorem visit_ok {st st' : State} {d : Nat} (h : visit st d = some st') :
    st'.nodes = st.nodes ∧ st'.env = st.env ∧ st'.facts = st.facts := by
  unfold visit at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem ext_of_eq {st st' : State} (n : st'.nodes = st.nodes) (en : st'.env = st.env)
    (f : st'.facts = st.facts) : Ext st st' := ⟨en, f, ⟨[], by simp [n]⟩⟩

theorem Inv.same {c : Ctx} {pids e v : List Nat} {st st' : State} (inv : Inv c pids e v st)
    (n : st'.nodes = st.nodes) (en : st'.env = st.env) (f : st'.facts = st.facts) : Inv c pids e v st' :=
  inv.ext (ext_of_eq n en f) (by rw [n]; exact inv.dag)

theorem Holds.same (S : Sem V) {st st' : State} {ρ u : Nat → V} (hold : Holds S st ρ u)
    (n : st'.nodes = st.nodes) (en : st'.env = st.env) (f : st'.facts = st.facts) : Holds S st' ρ u := by
  constructor
  · intro id k hk; rw [n]; rw [en] at hk; exact hold.env id k hk
  · intro f' hf; rw [n]; rw [f] at hf; exact hold.facts f' hf

/-- Assumed guard facts extend the invariant of the state they were added to. -/
theorem Inv.assumed {c : Ctx} {pids e v : List Nat} {st st' : State} {new : List IndexedFact}
    (inv : Inv c pids e v st) (n : st'.nodes = st.nodes) (en : st'.env = st.env)
    (f : st'.facts = st.facts ++ new) (keys : ∀ g ∈ new, Supp st.nodes v g.left ∧ Supp st.nodes v g.right) :
    Inv c pids e v st' := by
  refine ⟨by rw [n]; exact inv.dag, ?_, ?_, ?_, inv.plen, ?_, inv.pvars⟩
  · intro id; rw [en]; exact inv.envDom id
  · intro id k hk; rw [en] at hk; rw [n]; exact inv.envKey id k hk
  · intro g hg
    rw [f] at hg
    rw [n]
    rcases List.mem_append.mp hg with h | h
    · exact inv.factKey g h
    · exact keys g h
  · intro j h; rw [en]; exact inv.params j h

theorem take_mark (xs ys : List IndexedFact) : (xs ++ ys).take xs.length = xs := by simp

def Decreases (S : Sem V) [Inhabited V] (m : Measure) (a b : List V) : Prop :=
  b.length = a.length ∧ rank S m b < rank S m a

variable [Inhabited V]

def Sound (S : Sem V) (c : Ctx) (ev : Eval V) (go : List V → V) (pids v : List Nat) (t : Term)
    (st : State) (k : Nat) (st' : State) : Prop :=
  Ext st st' ∧ Supp st'.nodes v k ∧
  ∀ ρ u, Holds S st ρ u →
    (∀ b, Reach S c.own ev go ρ t b → Decreases S c.measure (pids.map ρ) b) ∧
    ∃ u', (∀ j < st.nodes.length, u' j = u j) ∧ Holds S st' ρ u' ∧ mean S st'.nodes ρ u' k = ev go ρ t

def SoundArgs (S : Sem V) (c : Ctx) (ev : Eval V) (go : List V → V) (pids v : List Nat) (ts : Terms)
    (st : State) (ks : List Nat) (st' : State) : Prop :=
  Ext st st' ∧ (∀ j ∈ ks, Supp st'.nodes v j) ∧
  ∀ ρ u, Holds S st ρ u →
    (∀ b, ReachArgs S c.own ev go ρ ts b → Decreases S c.measure (pids.map ρ) b) ∧
    ∃ u', (∀ j < st.nodes.length, u' j = u j) ∧ Holds S st' ρ u' ∧
      ks.map (mean S st'.nodes ρ u') = evs (ev go ρ) ts

def SoundArms (S : Sem V) (c : Ctx) (ev : Eval V) (go : List V → V) (pids : List Nat) (arms : Arms)
    (st st' : State) : Prop :=
  Ext st st' ∧
  ∀ ρ u, Holds S st ρ u →
    (∀ b, ReachArms S c.own ev go ρ arms b → Decreases S c.measure (pids.map ρ) b) ∧
    ∃ u', (∀ j < st.nodes.length, u' j = u j) ∧ Holds S st' ρ u'

end NativeProof.RecursiveSchemas
