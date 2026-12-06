import audit.NativeProof.RecursiveSchemaSound

/-! Declarations accepted by the modelled countdown walk. Every self-call in
`Reach` from an admitted body strictly decreases `(m + 1).toNat`. For a fixed
evaluator that obeys the term laws and is local, and a fixed ambient
environment, the emitted equation has a solution, and solutions agree on
argument lists of the declared arity. Under the conditional laws that solution
evaluates to the selected arm of the emitted `dite`; the guard is evaluated
with the solution, and nothing here identifies it with the Core requires
clauses or the else branch with the carrier default. `raw_descent` gives the
same descent for supplied scoped requires and body terms that pass
`checkRequires` and the walk, on inputs where the requires terms hold; it does
not take a Core function or compute `Source::term`. Admission does not keep a
reached call inside the declared domain. -/
namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

/-- Binder values for one argument list. -/
def bindAll (ρ0 : Nat → V) : List Nat → List V → Nat → V
  | p :: ps, x :: xs => bindV (bindAll ρ0 ps xs) p x
  | _, _ => ρ0

theorem bindAll_params (ρ0 : Nat → V) : ∀ (pids : List Nat) (a : List V), pids.Nodup →
    a.length = pids.length → pids.map (bindAll ρ0 pids a) = a
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, x :: xs, nd, h => by
    have pnot : p ∉ ps := (List.nodup_cons.mp nd).1
    have ih := bindAll_params ρ0 ps xs (List.nodup_cons.mp nd).2 (by simpa using h)
    have same : ps.map (bindAll ρ0 (p :: ps) (x :: xs)) = ps.map (bindAll ρ0 ps xs) := by
      apply List.map_congr_left
      intro q hq
      have : q ≠ p := fun e => pnot (e ▸ hq)
      simp [bindAll, bindV, this]
    rw [List.map_cons, same, ih]
    simp [bindAll, bindV]

/-! The initial walk state of `Descent::new`. -/

def startStep (acc : State × List Nat) (p : Nat) : State × List Nat :=
  let (k, st) := intern acc.1 (.var p)
  ({st with env := bindKey st.env p (some k)}, acc.2 ++ [k])

theorem start_eq (pids : List Nat) :
    start pids = pids.foldl startStep (⟨[], fun _ => none, [], maxNodes, 0⟩, []) := rfl

structure StartInv (acc : State × List Nat) (done : List Nat) : Prop where
  nodes : acc.1.nodes = done.map Sym.var
  keys : acc.2 = List.range done.length
  env : ∀ i k, acc.1.env i = some k ↔ done[k]? = some i
  facts : acc.1.facts = []

theorem find_none {sym : Sym} : ∀ {xs : List Sym}, sym ∉ xs → find sym xs = none
  | [], _ => rfl
  | x :: xs, h => by
    have ne : x ≠ sym := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [find, ne, if_false, find_none (fun m => h (List.mem_cons_of_mem _ m)), Option.map_none]

theorem startStep_inv {acc : State × List Nat} {done : List Nat} (inv : StartInv acc done) {p : Nat}
    (fresh : p ∉ done) : StartInv (startStep acc p) (done ++ [p]) := by
  have notIn : Sym.var p ∉ acc.1.nodes := by
    rw [inv.nodes]; simpa using fresh
  have hint : intern acc.1 (.var p) = (acc.1.nodes.length, {acc.1 with nodes := acc.1.nodes ++ [.var p]}) := by
    simp [intern, internsUnknown, find_none notIn]
  have len : acc.1.nodes.length = done.length := by rw [inv.nodes, List.length_map]
  simp only [startStep, hint]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [inv.nodes]
  · simp [inv.keys, len, List.range_succ]
  · intro i k
    simp only [bindKey, len]
    by_cases eq : i = p
    · subst eq
      simp only [if_true, Option.some.injEq]
      constructor
      · intro h; subst h; simp
      · intro h
        by_cases lt : k < done.length
        · rw [List.getElem?_append_left lt] at h
          exact absurd (List.mem_of_getElem? h) fresh
        · have bound := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_append, List.length_singleton] at bound
          omega
    · simp only [eq, if_false]
      rw [inv.env i k]
      by_cases lt : k < done.length
      · rw [List.getElem?_append_left lt]
      · constructor
        · intro h; exact absurd (List.getElem?_eq_some_iff.mp h).1 lt
        · intro h
          have bound := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_append, List.length_singleton] at bound
          have keq : k = done.length := by omega
          subst keq
          simp at h
          exact absurd h.symm eq
  · simpa using inv.facts

theorem start_fold : ∀ (ps : List Nat) (acc : State × List Nat) (done : List Nat), StartInv acc done →
    (done ++ ps).Nodup → StartInv (ps.foldl startStep acc) (done ++ ps)
  | [], acc, done, inv, _ => by simpa using inv
  | p :: ps, acc, done, inv, nd => by
    have fresh : p ∉ done := by
      intro h
      have := List.nodup_append.mp nd
      exact this.2.2 p h p (List.mem_cons_self ..) rfl
    have step := startStep_inv inv fresh
    have r := start_fold ps (startStep acc p) (done ++ [p]) step (by simpa using nd)
    simpa using r

theorem start_inv (pids : List Nat) (nd : pids.Nodup) : StartInv (start pids) pids := by
  rw [start_eq]
  have r := start_fold pids (⟨[], fun _ => none, [], maxNodes, 0⟩, []) [] ⟨rfl, rfl, by simp, rfl⟩ (by simpa using nd)
  simpa using r

/-- The start state satisfies the walk invariant and holds for every binder valuation. -/
theorem start_sound (S : Sem V) (own : Name) (m : Measure) (pids : List Nat) (nd : pids.Nodup) :
    Inv ⟨own, m, (start pids).2⟩ pids pids pids (start pids).1 ∧
      ∀ ρ u, Holds S (start pids).1 ρ u := by
  have si := start_inv pids nd
  have node : ∀ id k, (start pids).1.env id = some k → (start pids).1.nodes[k]? = some (.var id) := by
    intro id k h
    rw [si.nodes, List.getElem?_map, (si.env id k).mp h]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => h⟩, ?_⟩
  · intro k sym hk j mem
    rw [si.nodes, List.getElem?_map] at hk
    cases h : pids[k]? with
    | none => simp [h] at hk
    | some id => simp [h] at hk; subst hk; simp [Sym.children] at mem
  · intro id
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
      exact List.mem_of_getElem? ((si.env id k).mp hk)
    · intro h
      obtain ⟨k, hk, eq⟩ := List.getElem_of_mem h
      have : (start pids).1.env id = some k := (si.env id k).mpr (by rw [List.getElem?_eq_getElem hk, eq])
      simp [this]
  · intro id k hk
    exact .var (node id k hk) (List.mem_of_getElem? ((si.env id k).mp hk))
  · intro f hf; rw [si.facts] at hf; cases hf
  · simp [si.keys]
  · intro j h
    simp only [si.keys]
    rw [List.getElem?_range h]
    exact (si.env _ j).mpr (List.getElem?_eq_getElem h)
  · intro ρ u
    constructor
    · intro id k hk
      rw [mean, node id k hk]
      rfl
    · intro f hf; rw [si.facts] at hf; cases hf

/-! A well-founded fixpoint over reached arguments. -/

theorem fixpoint {A : Type} [Inhabited V] (r : A → Nat) (P : A → Prop) (F : (A → V) → A → V)
    (R : (A → V) → A → A → Prop)
    (dec : ∀ go a, P a → ∀ b, R go a b → P b ∧ r b < r a)
    (loc : ∀ go go' a, P a → (∀ b, R go a b → go b = go' b) → F go a = F go' a) :
    (∃ go, ∀ a, P a → go a = F go a) ∧
      (∀ g1 g2, (∀ a, P a → g1 a = F g1 a) → (∀ a, P a → g2 a = F g2 a) → ∀ a, P a → g1 a = g2 a) := by
  constructor
  · let wf := (measure r).wf
    let body : (a : A) → ((b : A) → r b < r a → V) → V :=
      fun a ih => F (fun b => if h : r b < r a then ih b h else default) a
    let fx : A → V := wf.fix body
    refine ⟨fx, fun a pa => ?_⟩
    have unfold : fx a = body a (fun b _ => fx b) := wf.fix_eq body a
    rw [unfold]
    apply loc _ fx a pa
    intro b hb
    have lt := (dec _ a pa b hb).2
    simp [lt]
  · intro g1 g2 h1 h2 a
    induction a using (measure r).wf.induction with
    | _ a ih =>
      intro pa
      rw [h1 a pa, h2 a pa]
      apply loc g1 g2 a pa
      intro b hb
      have d := dec g1 a pa b hb
      exact ih b d.2 d.1

/-! The declaration theorem. -/

/-- The evaluator consults the declaration being defined only at the calls that
evaluation reaches. -/
def Local (S : Sem V) (own : Name) (ev : Eval V) : Prop :=
  ∀ (go go' : List V → V) ρ t, (∀ b, Reach S own ev go ρ t b → go b = go' b) → ev go ρ t = ev go' ρ t

/-- Success of the modelled emitted-body walk (`logic.walk` from
`Descent::new`), with distinct parameters and the binder discipline `Scoped`.
Production `assess` also selects the measure, limits the parameter count, runs
the raw walk, checks carriers and the termination component and requires equal
nonzero call counts; none of that is part of `Admitted`. -/
structure Admitted (own : Name) (m : Measure) (pids : List Nat) (body : Term) : Prop where
  nodup : pids.Nodup
  binders : Scoped pids pids body
  accepted : ∃ k st', walk ⟨own, m, (start pids).2⟩ body 0 (start pids).1 = some (k, st')

variable [Inhabited V]

/-- Every self-call in `Reach` from an admitted body has the parameter arity
and a strictly smaller rank, whatever function interprets the recursive
calls. -/
theorem admitted_descent (S : Sem V) {own : Name} {ev : Eval V} (L : Laws S own ev) {m : Measure}
    {pids : List Nat} {body : Term} (adm : Admitted own m pids body) (ρ0 : Nat → V) (go : List V → V)
    (a : List V) (len : a.length = pids.length) (b : List V)
    (reach : Reach S own ev go (bindAll ρ0 pids a) body b) :
    b.length = a.length ∧ rank S m b < rank S m a := by
  obtain ⟨k, st', ok⟩ := adm.accepted
  obtain ⟨inv, holds⟩ := start_sound S own m pids adm.nodup
  have sound := (walk_sound S ⟨own, m, (start pids).2⟩ ev L go pids body 0 _ k st' pids pids ok adm.binders inv).2
  have d := (sound.2.2 (bindAll ρ0 pids a) (fun _ => default) (holds _ _)).1 b reach
  rw [bindAll_params ρ0 pids a adm.nodup len] at d
  exact d

/-- **Declaration theorem.** For a fixed lawful and local evaluator and a fixed
ambient environment, the equation of an admitted body has a solution, and any
two solutions agree on argument lists of its arity. -/
theorem admitted_unique (S : Sem V) {own : Name} {ev : Eval V} (L : Laws S own ev) (loc : Local S own ev)
    {m : Measure} {pids : List Nat} {body : Term} (adm : Admitted own m pids body) (ρ0 : Nat → V) :
    (∃ go : List V → V, ∀ a, a.length = pids.length → go a = ev go (bindAll ρ0 pids a) body) ∧
    (∀ g1 g2 : List V → V,
      (∀ a, a.length = pids.length → g1 a = ev g1 (bindAll ρ0 pids a) body) →
      (∀ a, a.length = pids.length → g2 a = ev g2 (bindAll ρ0 pids a) body) →
      ∀ a, a.length = pids.length → g1 a = g2 a) := by
  apply fixpoint (rank S m) (fun a => a.length = pids.length) (fun go a => ev go (bindAll ρ0 pids a) body)
    (fun go a b => Reach S own ev go (bindAll ρ0 pids a) body b)
  · intro go a pa b hb
    have d := admitted_descent S L adm ρ0 go a pa b hb
    exact ⟨d.1.trans pa, d.2⟩
  · intro go go' a _ agree
    exact loc go go' _ body agree

/-- The conditional law of `Dite`/`CDite`: the chosen arm sees the witness binder. -/
structure CondLaw (S : Sem V) (ev : Eval V) : Prop where
  yes : ∀ go ρ w g x y, S.holds (ev go ρ g) → ev go ρ (.cond w g x y) = ev go (bindW S ρ w) x
  no : ∀ go ρ w g x y, ¬S.holds (ev go ρ g) → ev go ρ (.cond w g x y) = ev go (bindW S ρ w) y

/-- For the emitted shape `dite domain body default`, the unique interpretation
satisfies the body equation on the domain and the default equation off it. -/
theorem admitted_domain (S : Sem V) {own : Name} {ev : Eval V} (L : Laws S own ev) (loc : Local S own ev)
    (C : CondLaw S ev) {m : Measure} {pids : List Nat} {w : Option Nat} {dom b dflt : Term}
    (adm : Admitted own m pids (.cond w dom b dflt)) (ρ0 : Nat → V) :
    ∃ go : List V → V,
      (∀ a, a.length = pids.length → go a = ev go (bindAll ρ0 pids a) (.cond w dom b dflt)) ∧
      (∀ g, (∀ a, a.length = pids.length → g a = ev g (bindAll ρ0 pids a) (.cond w dom b dflt)) →
        ∀ a, a.length = pids.length → g a = go a) ∧
      (∀ a, a.length = pids.length → S.holds (ev go (bindAll ρ0 pids a) dom) →
        go a = ev go (bindW S (bindAll ρ0 pids a) w) b) ∧
      (∀ a, a.length = pids.length → ¬S.holds (ev go (bindAll ρ0 pids a) dom) →
        go a = ev go (bindW S (bindAll ρ0 pids a) w) dflt) := by
  obtain ⟨⟨go, eqn⟩, uniq⟩ := admitted_unique S L loc adm ρ0
  refine ⟨go, eqn, fun g hg a ha => uniq g go hg eqn a ha, ?_, ?_⟩
  · intro a ha h; rw [eqn a ha]; exact C.yes go _ w dom b dflt h
  · intro a ha h; rw [eqn a ha]; exact C.no go _ w dom b dflt h

/-! The raw Core walk with requires clauses. -/

theorem walkList_sound (S : Sem V) (c : Ctx) (ev : Eval V) (L : Laws S c.own ev) (go : List V → V)
    (pids e v : List Nat) :
    ∀ (ts : List Term) (st : State) (ks : List Nat) (st' : State),
    walkList c ts st = some (ks, st') → (∀ t ∈ ts, Scoped e v t) → Inv c pids e v st →
    Inv c pids e v st' ∧ Ext st st' ∧ (∀ j ∈ ks, Supp st'.nodes v j) ∧ ks.length = ts.length ∧
      ∀ ρ u, Holds S st ρ u → ∃ u', (∀ j < st.nodes.length, u' j = u j) ∧ Holds S st' ρ u' ∧
        ∀ i (hk : i < ks.length) (ht : i < ts.length), mean S st'.nodes ρ u' ks[i] = ev go ρ ts[i]
  | [], st, ks, st', ok, _, inv => by
    simp only [walkList, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨inv, Ext.refl _, by simp, rfl, fun ρ u h => ⟨u, fun _ _ => rfl, h, fun i hk => by simp at hk⟩⟩
  | t :: ts, st, ks, st', ok, sc, inv => by
    simp only [walkList] at ok
    cases ht : walk c t 0 st with
    | none => simp [ht] at ok
    | some p =>
    obtain ⟨k1, st2⟩ := p
    simp only [ht] at ok
    cases hts : walkList c ts st2 with
    | none => simp [hts] at ok
    | some q =>
    obtain ⟨ks1, st3⟩ := q
    simp only [hts, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨inv2, x2, s2, sem2⟩ := walk_sound S c ev L go pids t 0 st k1 st2 e v ht (sc t (by simp)) inv
    obtain ⟨inv3, x3, s3, len3, sem3⟩ :=
      walkList_sound S c ev L go pids e v ts st2 ks1 st3 hts (fun r hr => sc r (by simp [hr])) inv2
    obtain ⟨more, hm⟩ := x3.nodes
    refine ⟨inv3, x2.trans x3, ?_, by simp [len3], ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · rw [hm]; exact s2.extend more
      · exact s3 j h
    · intro ρ u hold
      obtain ⟨_, u1, a1, h1, m1⟩ := sem2 ρ u hold
      obtain ⟨u2, a2, h2, m2⟩ := sem3 ρ u1 h1
      refine ⟨u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j hj), h2, ?_⟩
      intro i hk hti
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [← m1, hm]
        exact mean_extend S _ more ρ u1 u2 a2 k1 s2.lt
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact m2 i (by simpa using hk) (by simpa using hti)

omit [Inhabited V] in
theorem assumeAll_sound (S : Sem V) {vars : List Nat} :
    ∀ (gs : List Nat) (st st' : State), assumeAll gs st = some st' → Dag st.nodes →
    (∀ g ∈ gs, Supp st.nodes vars g) →
    st'.nodes = st.nodes ∧ st'.env = st.env ∧ ∃ new, st'.facts = st.facts ++ new ∧
      (∀ f ∈ new, Supp st.nodes vars f.left ∧ Supp st.nodes vars f.right) ∧
      ∀ ρ u, (∀ g ∈ gs, S.holds (mean S st.nodes ρ u g)) →
        ∀ f ∈ new, f.valid (fun j => S.asInt (mean S st.nodes ρ u j))
  | [], st, st', ok, _, _ => by
    simp only [assumeAll, Option.some.injEq] at ok
    subst ok
    exact ⟨rfl, rfl, [], by simp, by simp, by simp⟩
  | g :: gs, st, st', ok, dag, supp => by
    simp only [assumeAll] at ok
    cases h1 : assume st g true 0 with
    | none => simp [h1] at ok
    | some mid =>
    simp only [h1] at ok
    obtain ⟨n1, e1, new1, f1, k1, s1⟩ := assume_sound S st g true 0 mid h1 dag (supp g (by simp))
    obtain ⟨n2, e2, new2, f2, k2, s2⟩ := assumeAll_sound S gs mid st' ok (by rw [n1]; exact dag)
      (by intro j hj; rw [n1]; exact supp j (by simp [hj]))
    refine ⟨n2.trans n1, e2.trans e1, new1 ++ new2, by rw [f2, f1, List.append_assoc], ?_, ?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact k1 f h
      · rw [← n1]; exact k2 f h
    · intro ρ u all f hf
      rcases List.mem_append.mp hf with h | h
      · exact s1 ρ u (by simp [all g (by simp)]) f h
      · have := s2 ρ u (by intro j hj; rw [n1]; exact all j (by simp [hj])) f h
        rwa [n1] at this

/-- **Raw Core descent.** When the requires clauses and the original body pass
the raw walk (`Descent::check_requires` then `walk`), every call reached by
evaluating the original body on inputs that satisfy the requires clauses
strictly decreases the measure. -/
theorem raw_descent (S : Sem V) {own : Name} {ev : Eval V} (L : Laws S own ev) {m : Measure}
    {pids : List Nat} {reqs : List Term} {body : Term} (nd : pids.Nodup)
    (sreq : ∀ r ∈ reqs, Scoped pids pids r) (sbody : Scoped pids pids body) {st1 st2 : State} {k : Nat}
    (req : checkRequires ⟨own, m, (start pids).2⟩ reqs (start pids).1 = some st1)
    (ok : walk ⟨own, m, (start pids).2⟩ body 0 st1 = some (k, st2))
    (ρ0 : Nat → V) (go : List V → V) (a : List V) (len : a.length = pids.length)
    (pre : ∀ r ∈ reqs, S.holds (ev go (bindAll ρ0 pids a) r)) (b : List V)
    (reach : Reach S own ev go (bindAll ρ0 pids a) body b) :
    b.length = a.length ∧ rank S m b < rank S m a := by
  let c : Ctx := ⟨own, m, (start pids).2⟩
  obtain ⟨inv0, holds0⟩ := start_sound S own m pids nd
  unfold checkRequires at req
  cases hl : walkList c reqs (start pids).1 with
  | none => simp [c, hl] at req
  | some p =>
  obtain ⟨gs, stg⟩ := p
  simp only [c] at hl
  simp only [hl] at req
  by_cases calls : stg.calls ≠ 0
  · simp [calls] at req
  · simp only [calls, if_false] at req
    obtain ⟨invg, _, sg, lens, semg⟩ := walkList_sound S c ev L go pids pids pids reqs _ gs stg hl sreq inv0
    obtain ⟨n1, e1, new, f1, k1, s1⟩ := assumeAll_sound S gs stg st1 req invg.dag sg
    have inv1 := invg.assumed n1 e1 f1 k1
    let ρ := bindAll ρ0 pids a
    obtain ⟨u, _, hg, mg⟩ := semg ρ (fun _ => default) (holds0 _ _)
    have hold1 : Holds S st1 ρ u := by
      constructor
      · intro id key hk; rw [n1]; rw [e1] at hk; exact hg.env id key hk
      · intro f hf
        rw [f1] at hf
        rw [n1]
        rcases List.mem_append.mp hf with h | h
        · exact hg.facts f h
        · apply s1 ρ u _ f h
          intro g hgm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgm
          rw [mg i hi (by omega)]
          exact pre _ (List.getElem_mem _)
    have sound := (walk_sound S c ev L go pids body 0 st1 k st2 pids pids ok sbody inv1).2
    have d := (sound.2.2 ρ u hold1).1 b reach
    rw [bindAll_params ρ0 pids a nd len] at d
    exact d

end NativeProof.RecursiveSchemas
