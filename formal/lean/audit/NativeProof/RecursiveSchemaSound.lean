import audit.NativeProof.RecursiveSchemaWalk

namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

theorem evs_one {f : Term → V} {ts : Terms} {x : V} (h : evs f ts = [x]) :
    ∃ t, ts = .cons t .nil ∧ f t = x := by
  cases ts with
  | nil => simp [evs] at h
  | cons t ts =>
    cases ts with
    | nil => simp [evs] at h; exact ⟨t, rfl, h⟩
    | cons _ _ => simp [evs] at h

theorem evs_two {f : Term → V} {ts : Terms} {x y : V} (h : evs f ts = [x, y]) :
    ∃ t r, ts = .cons t (.cons r .nil) ∧ f t = x ∧ f r = y := by
  cases ts with
  | nil => simp [evs] at h
  | cons t ts =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨r, rfl, hr⟩ := evs_one h2
    exact ⟨t, r, rfl, h1, hr⟩

theorem evs_three {f : Term → V} {ts : Terms} {x y z : V} (h : evs f ts = [x, y, z]) :
    ∃ t r q, ts = .cons t (.cons r (.cons q .nil)) ∧ f t = x ∧ f r = y ∧ f q = z := by
  cases ts with
  | nil => simp [evs] at h
  | cons t ts =>
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨r, q, rfl, hr, hq⟩ := evs_two h2
    exact ⟨t, r, q, rfl, h1, hr, hq⟩

theorem builtin_shape {s : String} {ks : List Nat} {sym : Sym} (hb : builtin s ks = some sym) :
    sym ≠ .unknown ∧ sym.children = ks ∧ ∀ id, sym ≠ .var id := by
  match ks, hb with
  | [a], hb =>
    simp only [builtin] at hb
    split at hb
    · cases hb; exact ⟨by simp, rfl, by simp⟩
    · cases hb
  | [a, i], hb =>
    simp only [builtin] at hb
    split at hb
    · cases hb; exact ⟨by simp, rfl, by simp⟩
    · cases hb
  | [a, x, y], hb =>
    simp only [builtin, prefixSwap] at hb
    split at hb
    · cases hb; exact ⟨by simp, by simp [Sym.children], by simp⟩
    · cases hb

/-- The value of a recognized sequence operation is the meaning of its symbol. -/
theorem builtin_value (S : Sem V) {own : Name} {ev : Eval V} (L : Laws S own ev) (go : List V → V)
    (ρ : Nat → V) (here : V) (m : Nat → V) {s : String} {ks : List Nat} {args : Terms} {sym : Sym}
    (hb : builtin s ks = some sym) (vals : ks.map m = evs (ev go ρ) args) :
    symMean S ρ here m sym = ev go ρ (.app (.const s) args) := by
  match ks, hb with
  | [a], hb =>
    simp only [builtin] at hb
    split at hb
    next eq =>
      cases hb; subst eq
      obtain ⟨t, rfl, ht⟩ := evs_one vals.symm
      simp [symMean, L.len, ht]
    · cases hb
  | [a, i], hb =>
    simp only [builtin] at hb
    split at hb
    next eq =>
      cases hb; subst eq
      obtain ⟨t, r, rfl, ht, hr⟩ := evs_two vals.symm
      simp [symMean, L.get, ht, hr]
    · cases hb
  | [a, x, y], hb =>
    simp only [builtin, prefixSwap] at hb
    split at hb
    next eq =>
      cases hb; subst eq
      obtain ⟨t, r, q, rfl, ht, hr, hq⟩ := evs_three vals.symm
      simp [symMean, L.subrange, ht, hr, hq]
    · cases hb

theorem Holds.letBind (S : Sem V) {c : Ctx} {pids e v : List Nat} {st : State} {ρ u : Nat → V}
    (inv : Inv c pids e v st) (hold : Holds S st ρ u) {b r : Nat} {x : V}
    (fresh : b ∉ v) (notEnv : st.env b = none) (supp : Supp st.nodes v r)
    (val : mean S st.nodes ρ u r = x) :
    Holds S {st with env := bindKey st.env b (some r)} (bindV ρ b x) u := by
  have base := hold.bind S inv b x fresh notEnv
  constructor
  · intro id k hk
    simp only [bindKey] at hk
    by_cases eq : id = b
    · simp only [eq, if_true, Option.some.injEq] at hk
      subst hk eq
      simp only
      rw [supp.bindMean S fresh ρ u x, val]
      simp [bindV]
    · simp only [eq, if_false] at hk
      exact base.env id k hk
  · exact base.facts

theorem Inv.letBind {c : Ctx} {pids e v : List Nat} {st : State} (inv : Inv c pids e v st) {b r : Nat}
    (fresh : b ∉ v) (supp : Supp st.nodes v r) :
    Inv c pids (b :: e) v {st with env := bindKey st.env b (some r)} := by
  refine ⟨inv.dag, ?_, ?_, inv.factKey, inv.plen, ?_, inv.pvars⟩
  · intro id
    simp only [bindKey, List.mem_cons]
    by_cases eq : id = b
    · simp [eq]
    · simp only [eq, if_false, false_or]; exact inv.envDom id
  · intro id k hk
    simp only [bindKey] at hk
    by_cases eq : id = b
    · simp only [eq, if_true, Option.some.injEq] at hk; subst hk; exact supp
    · simp only [eq, if_false] at hk; exact inv.envKey id k hk
  · intro j h
    have ne : pids[j] ≠ b := fun eq => fresh (eq ▸ inv.pvars _ (List.getElem_mem h))
    simp only [bindKey, ne, if_false]
    exact inv.params j h

theorem bindKey_restore (env : Nat → Option Nat) (b r : Nat) (none' : env b = none) :
    bindKey (bindKey env b (some r)) b none = env := by
  funext i
  by_cases eq : i = b
  · subst eq; simp [bindKey, none']
  · simp [bindKey, eq]

variable [Inhabited V]

theorem finish_fresh (S : Sem V) (c : Ctx) (ev : Eval V) (go : List V → V) (pids e v : List Nat)
    (t : Term) {st st2 st' : State} {k : Nat}
    (hr : intern st2 .unknown = (k, st')) (inv2 : Inv c pids e v st2) (x : Ext st st2)
    (reach : ∀ ρ u, Holds S st ρ u → ∀ b, Reach S c.own ev go ρ t b → Decreases S c.measure (pids.map ρ) b)
    (carry : ∀ ρ u, Holds S st ρ u → ∃ u1, (∀ j < st.nodes.length, u1 j = u j) ∧ Holds S st2 ρ u1) :
    Inv c pids e v st' ∧ Sound S c ev go pids v t st k st' := by
  obtain ⟨x2, inv', supp, sem⟩ := intern_fresh S st2 inv2
  rw [hr] at x2 inv' supp sem
  refine ⟨inv', x.trans x2, supp, ?_⟩
  intro ρ u hold
  refine ⟨reach ρ u hold, ?_⟩
  obtain ⟨u1, a1, h1⟩ := carry ρ u hold
  obtain ⟨u', a', h', m'⟩ := sem ρ u1 (ev go ρ t) h1
  exact ⟨u', fun j hj => (a' j (Nat.lt_of_lt_of_le hj x.length)).trans (a1 j hj), h', m'⟩

theorem finish_known (S : Sem V) (c : Ctx) (ev : Eval V) (go : List V → V) (pids e v : List Nat)
    (t : Term) {st st2 st' : State} {k : Nat} {sym : Sym}
    (hr : intern st2 sym = (k, st')) (inv2 : Inv c pids e v st2) (x : Ext st st2) (ne : sym ≠ .unknown)
    (kids : ∀ j ∈ sym.children, Supp st2.nodes v j) (varOk : ∀ id, sym = .var id → id ∈ v)
    (reach : ∀ ρ u, Holds S st ρ u → ∀ b, Reach S c.own ev go ρ t b → Decreases S c.measure (pids.map ρ) b)
    (carry : ∀ ρ u, Holds S st ρ u → ∃ u1, (∀ j < st.nodes.length, u1 j = u j) ∧ Holds S st2 ρ u1 ∧
      symMean S ρ (u1 k) (mean S st2.nodes ρ u1) sym = ev go ρ t) :
    Inv c pids e v st' ∧ Sound S c ev go pids v t st k st' := by
  obtain ⟨x2, inv', supp, means⟩ := intern_sound S st2 sym inv2 ne kids varOk
  rw [hr] at x2 inv' supp means
  refine ⟨inv', x.trans x2, supp, ?_⟩
  intro ρ u hold
  refine ⟨reach ρ u hold, ?_⟩
  obtain ⟨u1, a1, h1, m1⟩ := carry ρ u hold
  exact ⟨u1, a1, h1.ext S inv2 x2 (fun _ _ => rfl), by rw [means ρ u1]; exact m1⟩

mutual
/-- **Walk soundness.** For any term accepted by the countdown walk, from any
state whose keys and facts are sound, every reached recursive call decreases
the rank and the returned key denotes the term's value. -/
theorem walk_sound (S : Sem V) (c : Ctx) (ev : Eval V) (L : Laws S c.own ev) (go : List V → V)
    (pids : List Nat) :
    ∀ (t : Term) (d : Nat) (st : State) (k : Nat) (st' : State) (e v : List Nat),
    walk c t d st = some (k, st') → Scoped e v t → Inv c pids e v st →
    Inv c pids e v st' ∧ Sound S c ev go pids v t st k st'
  | t, d, st, k, st', e, v, ok, sc, inv => by
    rw [walk] at ok
    cases hv : visit st d with
    | none => simp [hv] at ok
    | some st1 =>
    obtain ⟨n1, e1, f1⟩ := visit_ok hv
    have inv1 := inv.same n1 e1 f1
    have x1 := ext_of_eq n1 e1 f1
    have hold1 : ∀ ρ u, Holds S st ρ u → Holds S st1 ρ u := fun ρ u h => h.same S n1 e1 f1
    have len1 : st1.nodes.length = st.nodes.length := by rw [n1]
    simp only [hv] at ok
    match t with
    | .var id =>
      simp only [Scoped] at sc
      cases henv : st1.env id with
      | some key =>
        simp only [henv, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        refine ⟨inv1, x1, inv1.envKey id _ henv, ?_⟩
        intro ρ u hold
        refine ⟨(fun b h => by cases h), u, fun _ _ => rfl, hold1 ρ u hold, ?_⟩
        rw [(hold1 ρ u hold).env id _ henv, L.var]
      | none =>
        simp only [henv, Option.some.injEq] at ok
        have idv : id ∈ v := by
          rcases sc with h | h
          · exact absurd ((inv1.envDom id).mpr h) (by simp [henv])
          · exact h
        exact finish_known S c ev go pids e v _ ok inv1 x1 (by simp) (by simp [Sym.children])
          (by intro i h; cases h; exact idv) (fun _ _ _ b h => by cases h)
          (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold, by simp [symMean, L.var]⟩)
    | .int n =>
      simp only [Option.some.injEq] at ok
      by_cases range : inI128 n = true
      · simp only [range, if_true] at ok
        exact finish_known S c ev go pids e v _ ok inv1 x1 (by simp) (by simp [Sym.children])
          (by intro i h; cases h) (fun _ _ _ b h => by cases h)
          (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold, by simp [symMean, L.int]⟩)
      · simp only [range, Bool.false_eq_true, if_false] at ok
        exact finish_fresh S c ev go pids e v _ ok inv1 x1 (fun _ _ _ b h => by cases h)
          (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold⟩)
    | .leaf =>
      simp only [Option.some.injEq] at ok
      exact finish_fresh S c ev go pids e v _ ok inv1 x1 (fun _ _ _ b h => by cases h)
        (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold⟩)
    | .const _ =>
      simp only [Option.some.injEq] at ok
      exact finish_fresh S c ev go pids e v _ ok inv1 x1 (fun _ _ _ b h => by cases h)
        (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold⟩)
    | .specFn n =>
      by_cases self : n = c.own
      · subst self
        simp [bareSelfRejected] at ok
      · have : ¬(bareSelfRejected = true ∧ n = c.own) := fun h => self h.2
        simp only [this, if_false, Option.some.injEq] at ok
        exact finish_fresh S c ev go pids e v _ ok inv1 x1
          (fun _ _ _ b h => by cases h; exact absurd rfl self)
          (fun ρ u hold => ⟨u, fun _ _ => rfl, hold1 ρ u hold⟩)
    | .hole => simp at ok
    | .not a =>
      simp only [Scoped] at sc
      cases ha : walk c a (d + 1) st1 with
      | none => simp [ha] at ok
      | some p =>
      obtain ⟨k1, st2⟩ := p
      simp only [ha, Option.some.injEq] at ok
      obtain ⟨inv2, x2, s2, sem2⟩ := walk_sound S c ev L go pids a (d + 1) st1 k1 st2 e v ha sc inv1
      exact finish_known S c ev go pids e v _ ok inv2 (x1.trans x2) (by simp)
        (by intro j h; simp [Sym.children] at h; subst h; exact s2) (by intro i h; cases h)
        (fun ρ u hold b h => by cases h with | not h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
          exact ⟨u1, fun j hj => a1 j (by omega), h1, by simp [symMean, L.not, m1]⟩)
    | .infixE op a y =>
      simp only [Scoped] at sc
      cases ha : walk c a (d + 1) st1 with
      | none => simp [ha] at ok
      | some p =>
      obtain ⟨k1, st2⟩ := p
      simp only [ha] at ok
      cases hy : walk c y (d + 1) st2 with
      | none => simp [hy] at ok
      | some q =>
      obtain ⟨k2, st3⟩ := q
      simp only [hy, Option.some.injEq] at ok
      obtain ⟨inv2, x2, s2, sem2⟩ := walk_sound S c ev L go pids a (d + 1) st1 k1 st2 e v ha sc.1 inv1
      obtain ⟨inv3, x3, s3, sem3⟩ := walk_sound S c ev L go pids y (d + 1) st2 k2 st3 e v hy sc.2 inv2
      obtain ⟨more, hm⟩ := x3.nodes
      have s2' : Supp st3.nodes v k1 := by rw [hm]; exact s2.extend more
      exact finish_known S c ev go pids e v _ ok inv3 ((x1.trans x2).trans x3)
        (by simp [infixSym, infixSwap])
        (by
          intro j h
          simp [infixSym, infixSwap, Sym.children] at h
          rcases h with rfl | rfl
          · exact s2'
          · exact s3)
        (by intro i h; simp [infixSym, infixSwap] at h)
        (fun ρ u hold b h => by
          cases h with
          | infixL h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h
          | infixR h =>
            obtain ⟨_, u1, _, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
            exact (sem3 ρ u1 h1).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
          obtain ⟨_, u2, a2, h2, m2⟩ := sem3 ρ u1 h1
          refine ⟨u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j (by omega)), h2, ?_⟩
          have k1v : mean S st3.nodes ρ u2 k1 = mean S st2.nodes ρ u1 k1 := by
            rw [hm]; exact mean_extend S _ more ρ u1 u2 a2 k1 s2.lt
          simp only [infixSym, infixSwap, Bool.false_eq_true, if_false, symMean]
          rw [k1v, m1, m2, L.infixE])
    | .opaque1 a =>
      simp only [Scoped] at sc
      cases ha : walk c a (d + 1) st1 with
      | none => simp [ha] at ok
      | some p =>
      obtain ⟨k1, st2⟩ := p
      simp only [ha, Option.some.injEq] at ok
      obtain ⟨inv2, x2, _, sem2⟩ := walk_sound S c ev L go pids a (d + 1) st1 k1 st2 e v ha sc inv1
      exact finish_fresh S c ev go pids e v _ ok inv2 (x1.trans x2)
        (fun ρ u hold b h => by cases h with | op1 h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
          exact ⟨u1, fun j hj => a1 j (by omega), h1⟩)
    | .opaque2 a y =>
      simp only [Scoped] at sc
      cases ha : walk c a (d + 1) st1 with
      | none => simp [ha] at ok
      | some p =>
      obtain ⟨k1, st2⟩ := p
      simp only [ha] at ok
      cases hy : walk c y (d + 1) st2 with
      | none => simp [hy] at ok
      | some q =>
      obtain ⟨k2, st3⟩ := q
      simp only [hy, Option.some.injEq] at ok
      obtain ⟨inv2, x2, _, sem2⟩ := walk_sound S c ev L go pids a (d + 1) st1 k1 st2 e v ha sc.1 inv1
      obtain ⟨inv3, x3, _, sem3⟩ := walk_sound S c ev L go pids y (d + 1) st2 k2 st3 e v hy sc.2 inv2
      exact finish_fresh S c ev go pids e v _ ok inv3 ((x1.trans x2).trans x3)
        (fun ρ u hold b h => by
          cases h with
          | op2L h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h
          | op2R h =>
            obtain ⟨_, u1, _, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
            exact (sem3 ρ u1 h1).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
          obtain ⟨_, u2, a2, h2, _⟩ := sem3 ρ u1 h1
          exact ⟨u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j (by omega)), h2⟩)
    | .opaqueN xs =>
      simp only [Scoped] at sc
      cases hx : walkArgs c xs (d + 1) st1 with
      | none => simp [hx] at ok
      | some p =>
      obtain ⟨ks, st2⟩ := p
      simp only [hx, Option.some.injEq] at ok
      obtain ⟨inv2, x2, _, sem2⟩ := walkArgs_sound S c ev L go pids xs (d + 1) st1 ks st2 e v hx sc inv1
      exact finish_fresh S c ev go pids e v _ ok inv2 (x1.trans x2)
        (fun ρ u hold b h => by cases h with | opN h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
          exact ⟨u1, fun j hj => a1 j (by omega), h1⟩)
    | .quant b body =>
      simp only [Scoped] at sc
      obtain ⟨bv, sbody⟩ := sc
      by_cases col : quantifierCollision = true ∧ (st1.env b).isSome = true
      · simp [col] at ok
      · simp only [col, if_false, quantifierBody, if_true] at ok
        have notEnv : st1.env b = none := by
          cases h : st1.env b with
          | none => rfl
          | some _ => exact absurd ⟨rfl, by simp [h]⟩ col
        cases hb : walk c body (d + 1) st1 with
        | none => simp [hb] at ok
        | some p =>
        obtain ⟨k1, st2⟩ := p
        simp only [hb, Option.some.injEq] at ok
        have invb := inv1.vars (v' := b :: v) (fun x hx => List.mem_cons_of_mem _ hx)
        obtain ⟨inv2b, x2, _, sem2⟩ :=
          walk_sound S c ev L go pids body (d + 1) st1 k1 st2 e (b :: v) hb sbody invb
        have inv2 := inv1.ext x2 inv2b.dag
        exact finish_fresh S c ev go pids e v _ ok inv2 (x1.trans x2)
          (fun ρ u hold b' h => by
            cases h with
            | quant x h =>
              have hb' := (hold1 ρ u hold).bind S inv1 b x bv notEnv
              have r := (sem2 (bindV ρ b x) u hb').1 b' h
              rwa [pids_bind inv.pvars bv] at r)
          (fun ρ u hold => ⟨u, fun _ _ => rfl, (hold1 ρ u hold).ext S inv1 x2 (fun _ _ => rfl)⟩)
    | .letE b rhs body =>
      simp only [Scoped] at sc
      obtain ⟨srhs, bv, sbody⟩ := sc
      cases hr : walk c rhs (d + 1) st1 with
      | none => simp [hr] at ok
      | some p =>
      obtain ⟨r, st2⟩ := p
      simp only [hr] at ok
      obtain ⟨inv2, x2, s2, sem2⟩ := walk_sound S c ev L go pids rhs (d + 1) st1 r st2 e v hr srhs inv1
      by_cases col : letCollision = true ∧ (st2.env b).isSome = true
      · simp [col] at ok
      · simp only [col, if_false] at ok
        have notEnv : st2.env b = none := by
          cases h : st2.env b with
          | none => rfl
          | some _ => exact absurd ⟨rfl, by simp [h]⟩ col
        cases hbody : walk c body (d + 1) {st2 with env := bindKey st2.env b (some r)} with
        | none => simp [hbody] at ok
        | some q =>
        obtain ⟨k1, st3⟩ := q
        simp only [hbody, letReturnsBody, if_true, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        have invb := inv2.letBind bv s2
        obtain ⟨_, x3, s3, sem3⟩ := walk_sound S c ev L go pids body (d + 1) _ k1 st3 (b :: e) v hbody sbody invb
        obtain ⟨more, hm⟩ := x3.nodes
        have x3' : Ext st2 {st3 with env := bindKey st3.env b none} := by
          refine ⟨?_, x3.facts, ⟨more, hm⟩⟩
          simp only [x3.env]
          exact bindKey_restore st2.env b r notEnv
        have inv4 := inv2.ext x3' (by have := (walk_sound S c ev L go pids body (d + 1) _ k1 st3 (b :: e) v hbody sbody invb).1.dag; exact this)
        refine ⟨inv4, (x1.trans x2).trans x3', s3, ?_⟩
        intro ρ u hold
        obtain ⟨reach2, u1, a1, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
        have hb := h1.letBind S inv2 bv notEnv s2 m1
        obtain ⟨reach3, u2, a2, h2, m2⟩ := sem3 _ u1 hb
        refine ⟨?_, u2, fun j hj => (a2 j (by dsimp only; have := x2.length; omega)).trans (a1 j (by omega)),
          h1.ext S inv2 x3' a2, ?_⟩
        · intro b' h
          cases h with
          | letV h => exact reach2 b' h
          | letB h =>
            have r := reach3 b' h
            rwa [pids_bind inv.pvars bv] at r
        · simp only
          rw [← s3.bindMean S bv ρ u2 (ev go ρ rhs), m2, L.letE]
    | .cond w g x y =>
      simp only [Scoped] at sc
      obtain ⟨sg, fresh, sx, sy⟩ := sc
      cases hg : walk c g (d + 1) st1 with
      | none => simp [hg] at ok
      | some p =>
      obtain ⟨gk, st2⟩ := p
      simp only [hg] at ok
      obtain ⟨inv2, x2, sgk, sem2⟩ := walk_sound S c ev L go pids g (d + 1) st1 gk st2 e v hg sg inv1
      cases hy1 : assume st2 gk trueScope (d + 1) with
      | none => simp [hy1] at ok
      | some st3 =>
      simp only [hy1] at ok
      obtain ⟨n3, e3, new1, f3, k3, sem3⟩ := assume_sound S st2 gk trueScope (d + 1) st3 hy1 inv2.dag sgk
      have inv3 := (inv2.assumed n3 e3 f3 k3).vars (v' := scopeVars v w) (by
        intro z hz; cases w <;> simp [scopeVars, hz])
      cases hx : walk c x (d + 1) st3 with
      | none => simp [hx] at ok
      | some q =>
      obtain ⟨kx, st4⟩ := q
      simp only [hx] at ok
      obtain ⟨inv4, x4, _, sem4⟩ := walk_sound S c ev L go pids x (d + 1) st3 kx st4 e _ hx sx inv3
      cases hy2 : assume {st4 with facts := st4.facts.take st2.facts.length} gk falseScope (d + 1) with
      | none => simp [hy2] at ok
      | some st5 =>
      simp only [hy2] at ok
      have restore4 : st4.facts.take st2.facts.length = st2.facts := by rw [x4.facts, f3]; exact take_mark _ _
      obtain ⟨more4, hm4⟩ := x4.nodes
      have x4' : Ext st2 {st4 with facts := st4.facts.take st2.facts.length} :=
        ⟨by simp only; rw [x4.env, e3], restore4, ⟨more4, by simp only; rw [hm4, n3]⟩⟩
      have inv4' := inv2.ext x4' inv4.dag
      have sgk4 : Supp st4.nodes v gk := by rw [hm4, n3]; exact sgk.extend more4
      obtain ⟨n5, e5, new2, f5, k5, sem5⟩ := assume_sound S _ gk falseScope (d + 1) st5 hy2 inv4.dag sgk4
      have inv5 := (inv4'.assumed n5 e5 f5 k5).vars (v' := scopeVars v w) (by
        intro z hz; cases w <;> simp [scopeVars, hz])
      cases hyy : walk c y (d + 1) st5 with
      | none => simp [hyy] at ok
      | some q =>
      obtain ⟨ky, st6⟩ := q
      simp only [hyy, Option.some.injEq] at ok
      obtain ⟨inv6, x6, _, sem6⟩ := walk_sound S c ev L go pids y (d + 1) st5 ky st6 e _ hyy sy inv5
      have restore6 : st6.facts.take st2.facts.length = st2.facts := by
        rw [x6.facts, f5]; simp only; rw [restore4]; exact take_mark _ _
      obtain ⟨more6, hm6⟩ := x6.nodes
      have x6' : Ext st2 {st6 with facts := st6.facts.take st2.facts.length} :=
        ⟨by simp only; rw [x6.env, e5]; simp only; rw [x4.env, e3], restore6,
          ⟨more4 ++ more6, by simp only; rw [hm6, n5]; simp only; rw [hm4, n3, List.append_assoc]⟩⟩
      have inv6' := inv2.ext x6' inv6.dag
      -- Facts for the two arms, under the scope of the proof witness.
      have armTrue : ∀ ρ u, Holds S st2 ρ u → S.holds (mean S st2.nodes ρ u gk) →
          Holds S st3 (bindW S ρ w) u := by
        intro ρ u hold truth
        have hw := hold.scope S inv2 fresh S.witness
        constructor
        · intro id k hk; rw [n3]; rw [e3] at hk; exact hw.env id k hk
        · intro f hf
          rw [f3] at hf
          rw [n3]
          rcases List.mem_append.mp hf with h | h
          · exact hw.facts f h
          · apply sem3 (bindW S ρ w) u _ f h
            rw [bindW, sgk.scope S fresh ρ u S.witness]
            simp [trueScope, truth]
      have armFalse : ∀ ρ u, Holds S st2 ρ u → ¬S.holds (mean S st2.nodes ρ u gk) →
          Holds S st5 (bindW S ρ w) u := by
        intro ρ u hold truth
        have hw := (hold.ext S inv2 x4' (fun _ _ => rfl)).scope S inv4' fresh S.witness
        constructor
        · intro id k hk; rw [n5]; rw [e5] at hk; exact hw.env id k hk
        · intro f hf
          rw [f5] at hf
          rw [n5]
          rcases List.mem_append.mp hf with h | h
          · exact hw.facts f h
          · apply sem5 (bindW S ρ w) u _ f h
            have same : mean S st4.nodes ρ u gk = mean S st2.nodes ρ u gk := by
              rw [hm4, n3]; exact mean_extend S _ more4 ρ u u (fun _ _ => rfl) gk sgk.lt
            simp only
            rw [bindW, sgk4.scope S fresh ρ u S.witness, same]
            simp [falseScope, truth]
      exact finish_fresh S c ev go pids e v _ ok inv6' (x1.trans x2 |>.trans x6')
        (fun ρ u hold b h => by
          obtain ⟨reach2, u1, _, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
          cases h with
          | guard h => exact reach2 b h
          | yes chosen h =>
            have r := (sem4 _ u1 (armTrue ρ u1 h1 (by rw [m1]; exact chosen))).1 b h
            rwa [bindW, pids_scope inv.pvars fresh] at r
          | no chosen h =>
            have r := (sem6 _ u1 (armFalse ρ u1 h1 (by rw [m1]; exact chosen))).1 b h
            rwa [bindW, pids_scope inv.pvars fresh] at r)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
          exact ⟨u1, fun j hj => a1 j (by omega), h1.ext S inv2 x6' (fun _ _ => rfl)⟩)
    | .matchE s arms =>
      simp only [Scoped] at sc
      cases hs : walk c s (d + 1) st1 with
      | none => simp [hs] at ok
      | some p =>
      obtain ⟨k1, st2⟩ := p
      simp only [hs] at ok
      cases ha : walkArms c arms (d + 1) st2 with
      | none => simp [ha] at ok
      | some st3 =>
      simp only [ha, Option.some.injEq] at ok
      obtain ⟨inv2, x2, _, sem2⟩ := walk_sound S c ev L go pids s (d + 1) st1 k1 st2 e v hs sc.1 inv1
      obtain ⟨inv3, x3, sem3⟩ := walkArms_sound S c ev L go pids arms (d + 1) st2 st3 e v ha sc.2 inv2
      exact finish_fresh S c ev go pids e v _ ok inv3 ((x1.trans x2).trans x3)
        (fun ρ u hold b h => by
          cases h with
          | scrut h => exact (sem2 ρ u (hold1 ρ u hold)).1 b h
          | arm h =>
            obtain ⟨_, u1, _, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
            exact (sem3 ρ u1 h1).1 b h)
        (fun ρ u hold => by
          obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
          obtain ⟨_, u2, a2, h2⟩ := sem3 ρ u1 h1
          exact ⟨u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j (by omega)), h2⟩)
    | .app head args =>
      simp only [Scoped] at sc
      obtain ⟨shead, sargs⟩ := sc
      cases hx : walkArgs c args (d + 1) st1 with
      | none => simp [hx] at ok
      | some p =>
      obtain ⟨ks, st2⟩ := p
      simp only [hx] at ok
      obtain ⟨inv2, x2, sks, sem2⟩ := walkArgs_sound S c ev L go pids args (d + 1) st1 ks st2 e v hx sargs inv1
      have argReach : ∀ ρ u, Holds S st ρ u → ∀ b, ReachArgs S c.own ev go ρ args b →
          Decreases S c.measure (pids.map ρ) b := fun ρ u hold => (sem2 ρ u (hold1 ρ u hold)).1
      split at ok
      next n =>
        by_cases self : n = c.own
        · subst self
          simp only [if_true, selfCallChecked] at ok
          cases hd : descent c st2 ks with
          | none => simp [hd] at ok
          | some st3 =>
          simp only [hd, Option.some.injEq] at ok
          obtain ⟨x3, dag3, _, _, klen, dec⟩ := descent_sound S st2 st3 ks hd inv2 sks
          have x3' : Ext st2 {st3 with calls := st3.calls + 1} := ⟨x3.env, x3.facts, x3.nodes⟩
          have inv3 := inv2.ext x3' dag3
          exact finish_fresh S c ev go pids e v _ ok inv3 ((x1.trans x2).trans x3')
            (fun ρ u hold b h => by
              cases h with
              | self =>
                obtain ⟨_, u1, _, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
                rw [← m1]
                refine ⟨by simp [klen], dec ρ u1 h1⟩
              | args h => exact argReach ρ u hold b h
              | head notFn _ => exact absurd rfl (notFn c.own))
            (fun ρ u hold => by
              obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
              exact ⟨u1, fun j hj => a1 j (by omega), h1.ext S inv2 x3' (fun _ _ => rfl)⟩)
        · simp only [self, if_false, Option.some.injEq] at ok
          exact finish_known S c ev go pids e v _ ok inv2 (x1.trans x2) (by simp)
            (by simpa [Sym.children] using sks) (by intro i h; cases h)
            (fun ρ u hold b h => by
              cases h with
              | self => exact absurd rfl self
              | args h => exact argReach ρ u hold b h
              | head notFn _ => exact absurd rfl (notFn n))
            (fun ρ u hold => by
              obtain ⟨_, u1, a1, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
              exact ⟨u1, fun j hj => a1 j (by omega), h1, by simp [symMean, m1, L.callee _ _ _ _ self]⟩)
      next head0 _ _ sym notFn hb =>
        simp only [Option.some.injEq] at ok
        cases head0 with
        | const s =>
          simp only [headBuiltin] at hb
          obtain ⟨ne, kids, notVar⟩ := builtin_shape hb
          exact finish_known S c ev go pids e v _ ok inv2 (x1.trans x2) ne
            (by rw [kids]; exact sks) (fun id h => absurd h (notVar id))
            (fun ρ u hold b h => by
              cases h with
              | args h => exact argReach ρ u hold b h
              | head _ h => cases h)
            (fun ρ u hold => by
              obtain ⟨_, u1, a1, h1, m1⟩ := sem2 ρ u (hold1 ρ u hold)
              exact ⟨u1, fun j hj => a1 j (by omega), h1, builtin_value S L go ρ _ _ hb m1⟩)
        | _ => simp [headBuiltin] at hb
      next head0 _ _ notFn hb =>
        simp only [fallbackHead, if_true] at ok
        cases hh : walk c head0 (d + 1) st2 with
        | none => simp [hh] at ok
        | some q =>
        obtain ⟨kh, st3⟩ := q
        simp only [hh, Option.some.injEq] at ok
        obtain ⟨inv3, x3, _, sem3⟩ := walk_sound S c ev L go pids head0 (d + 1) st2 kh st3 e v hh shead inv2
        exact finish_fresh S c ev go pids e v _ ok inv3 ((x1.trans x2).trans x3)
          (fun ρ u hold b h => by
            cases h with
            | self => exact absurd rfl (notFn c.own)
            | args h => exact argReach ρ u hold b h
            | head _ h =>
              obtain ⟨_, u1, _, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
              exact (sem3 ρ u1 h1).1 b h)
          (fun ρ u hold => by
            obtain ⟨_, u1, a1, h1, _⟩ := sem2 ρ u (hold1 ρ u hold)
            obtain ⟨_, u2, a2, h2, _⟩ := sem3 ρ u1 h1
            exact ⟨u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j (by omega)), h2⟩)
termination_by structural t => t
theorem walkArgs_sound (S : Sem V) (c : Ctx) (ev : Eval V) (L : Laws S c.own ev) (go : List V → V)
    (pids : List Nat) :
    ∀ (ts : Terms) (d : Nat) (st : State) (ks : List Nat) (st' : State) (e v : List Nat),
    walkArgs c ts d st = some (ks, st') → ScopedArgs e v ts → Inv c pids e v st →
    Inv c pids e v st' ∧ SoundArgs S c ev go pids v ts st ks st'
  | .nil, d, st, ks, st', e, v, ok, _, inv => by
    simp only [walkArgs, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨inv, Ext.refl _, by simp, ?_⟩
    intro ρ u hold
    exact ⟨(fun b h => by cases h), u, fun _ _ => rfl, hold, by simp [evs]⟩
  | .cons t ts, d, st, ks, st', e, v, ok, sc, inv => by
    simp only [ScopedArgs] at sc
    simp only [walkArgs] at ok
    cases ht : walk c t d st with
    | none => simp [ht] at ok
    | some p =>
    obtain ⟨k1, st2⟩ := p
    simp only [ht] at ok
    cases hts : walkArgs c ts d st2 with
    | none => simp [hts] at ok
    | some q =>
    obtain ⟨ks1, st3⟩ := q
    simp only [hts, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨inv2, x2, s2, sem2⟩ := walk_sound S c ev L go pids t d st k1 st2 e v ht sc.1 inv
    obtain ⟨inv3, x3, s3, sem3⟩ := walkArgs_sound S c ev L go pids ts d st2 ks1 st3 e v hts sc.2 inv2
    obtain ⟨more, hm⟩ := x3.nodes
    refine ⟨inv3, x2.trans x3, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · rw [hm]; exact s2.extend more
      · exact s3 j h
    · intro ρ u hold
      obtain ⟨reach2, u1, a1, h1, m1⟩ := sem2 ρ u hold
      obtain ⟨reach3, u2, a2, h2, m2⟩ := sem3 ρ u1 h1
      refine ⟨?_, u2, fun j hj => (a2 j (by have := x2.length; omega)).trans (a1 j hj), h2, ?_⟩
      · intro b h
        cases h with
        | here h => exact reach2 b h
        | there h => exact reach3 b h
      · have k1v : mean S st3.nodes ρ u2 k1 = mean S st2.nodes ρ u1 k1 := by
          rw [hm]; exact mean_extend S _ more ρ u1 u2 a2 k1 s2.lt
        simp only [List.map_cons, evs, k1v, m1, m2]
theorem walkArms_sound (S : Sem V) (c : Ctx) (ev : Eval V) (L : Laws S c.own ev) (go : List V → V)
    (pids : List Nat) :
    ∀ (arms : Arms) (d : Nat) (st : State) (st' : State) (e v : List Nat),
    walkArms c arms d st = some st' → ScopedArms e v arms → Inv c pids e v st →
    Inv c pids e v st' ∧ SoundArms S c ev go pids arms st st'
  | .nil, d, st, st', e, v, ok, _, inv => by
    simp only [walkArms, Option.some.injEq] at ok
    subst ok
    exact ⟨inv, Ext.refl _, fun ρ u hold => ⟨(fun b h => by cases h), u, fun _ _ => rfl, hold⟩⟩
  | .cons binder t rest, d, st, st', e, v, ok, sc, inv => by
    simp only [ScopedArms] at sc
    obtain ⟨fresh, st_, srest⟩ := sc
    simp only [walkArms] at ok
    cases ht : walk c t d st with
    | none => simp [ht] at ok
    | some p =>
    obtain ⟨k1, st2⟩ := p
    simp only [ht] at ok
    have invb := inv.vars (v' := scopeVars v binder) (by intro z hz; cases binder <;> simp [scopeVars, hz])
    obtain ⟨inv2b, x2, _, sem2⟩ := walk_sound S c ev L go pids t d st k1 st2 e _ ht st_ invb
    have inv2 := inv.ext x2 inv2b.dag
    obtain ⟨inv3, x3, sem3⟩ := walkArms_sound S c ev L go pids rest d st2 st' e v ok srest inv2
    refine ⟨inv3, x2.trans x3, ?_⟩
    intro ρ u hold
    have hold2 := hold.ext S inv x2 (fun _ _ => rfl)
    obtain ⟨reach3, u3, a3, h3⟩ := sem3 ρ u hold2
    refine ⟨?_, u3, fun j hj => a3 j (by have := x2.length; omega), h3⟩
    intro b h
    cases h with
    | here x h =>
      have r := (sem2 _ u (hold.scope S inv fresh x)).1 b h
      rwa [pids_scope inv.pvars fresh] at r
    | there h => exact reach3 b h
end

end NativeProof.RecursiveSchemas
