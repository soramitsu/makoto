import audit.NativeProof.RecursiveSchemaKeys

/-! Guard facts and the call decision of `descends`, interpreted on the
actual interned keys. -/
namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

private theorem fact_valid (rel : Relation) (truth : Bool) (a b : Nat) (value : Nat → Int)
    (h : hasTruth (Descent.holds rel (value a) (value b)) truth) : (fact rel truth a b).valid value := by
  have checked := normalize_sound rel (value a) (value b) truth h
  refine ⟨⟨rel, truth, by cases rel <;> cases truth <;> rfl⟩, ?_⟩
  cases rel <;> cases truth <;> simpa [normalize, Fact.valid, fact, Descent.fact] using checked

theorem assumeF_sound (S : Sem V) {vars : List Nat} : ∀ (fuel : Nat) (st : State) (k : Nat) (truth : Bool)
    (d : Nat) (st' : State), assumeF fuel st k truth d = some st' → Dag st.nodes →
    Supp st.nodes vars k →
    st'.nodes = st.nodes ∧ st'.env = st.env ∧ ∃ new, st'.facts = st.facts ++ new ∧
      (∀ f ∈ new, Supp st.nodes vars f.left ∧ Supp st.nodes vars f.right) ∧
      ∀ ρ u, (S.holds (mean S st.nodes ρ u k) ↔ truth = true) →
        ∀ f ∈ new, f.valid (fun j => S.asInt (mean S st.nodes ρ u j))
  | 0, _, _, _, _, _, ok, _, _ => by simp [assumeF] at ok
  | fuel + 1, st, k, truth, d, st', ok, dag, supp => by
    unfold assumeF at ok
    split at ok
    · cases ok
    next stop =>
      simp only at ok
      split at ok
      next a hk =>
        have r := assumeF_sound S fuel _ a (!truth) (d + 1) st' ok dag (supp.children hk a (by simp [Sym.children]))
        obtain ⟨nodes, env, new, facts, keys, sem⟩ := r
        refine ⟨nodes, env, new, facts, keys, ?_⟩
        intro ρ u truthOf
        apply sem ρ u
        rw [mean_at S dag hk] at truthOf
        simp only [symMean, S.not_view] at truthOf
        cases truth <;> simp_all
      next op a b hk =>
        have ka := supp.children hk a (by simp [Sym.children])
        have kb := supp.children hk b (by simp [Sym.children])
        split at ok
        next both =>
          obtain ⟨rfl, rfl⟩ := both
          split at ok
          · cases ok
          next mid hmid =>
            obtain ⟨n1, e1, new1, f1, k1, s1⟩ := assumeF_sound S fuel _ a true (d + 1) mid hmid dag ka
            simp only at n1
            obtain ⟨n2, e2, new2, f2, k2, s2⟩ :=
              assumeF_sound S fuel mid b true (d + 1) st' ok (by rw [n1]; exact dag) (by rw [n1]; exact kb)
            refine ⟨n2.trans n1, e2.trans e1, new1 ++ new2, ?_, ?_, ?_⟩
            · rw [f2, f1, List.append_assoc]
            · intro f hf
              rcases List.mem_append.mp hf with h | h
              · exact k1 f h
              · rw [← n1]; exact k2 f h
            · intro ρ u truthOf
              rw [mean_at S dag hk] at truthOf
              simp only [symMean, S.and_view] at truthOf
              have hab := truthOf.mpr (by simp)
              intro f hf
              rcases List.mem_append.mp hf with h | h
              · exact s1 ρ u (by simp [hab.1]) f h
              · have := s2 ρ u (by rw [n1]; simp [hab.2]) f h
                rwa [n1] at this
        next notBoth =>
          split at ok
          · cases ok
            exact ⟨rfl, rfl, [], by simp, by simp, by simp⟩
          next rel hrel =>
            split at ok
            · cases ok
            · cases ok
              refine ⟨rfl, rfl, [fact rel truth a b], rfl, ?_, ?_⟩
              · intro f hf
                simp only [List.mem_singleton] at hf
                subst hf
                unfold fact
                cases normalize rel truth with
                | mk r swap => cases swap <;> exact ⟨by simpa, by simpa⟩
              · intro ρ u truthOf f hf
                simp only [List.mem_singleton] at hf
                subst hf
                apply fact_valid
                rw [mean_at S dag hk] at truthOf
                simp only [symMean] at truthOf
                have view := S.rel_view op rel (mean S st.nodes ρ u a) (mean S st.nodes ρ u b) hrel
                cases truth <;> simp_all [hasTruth]
      · cases ok
        exact ⟨rfl, rfl, [], by simp, by simp, by simp⟩

/-- Every fact recorded while assuming a guard holds whenever the guard's key
has the assumed truth value. -/
theorem assume_sound (S : Sem V) {vars : List Nat} (st : State) (k : Nat) (truth : Bool) (d : Nat)
    (st' : State) (ok : assume st k truth d = some st') (dag : Dag st.nodes) (supp : Supp st.nodes vars k) :
    st'.nodes = st.nodes ∧ st'.env = st.env ∧ ∃ new, st'.facts = st.facts ++ new ∧
      (∀ f ∈ new, Supp st.nodes vars f.left ∧ Supp st.nodes vars f.right) ∧
      ∀ ρ u, (S.holds (mean S st.nodes ρ u k) ↔ truth = true) →
        ∀ f ∈ new, f.valid (fun j => S.asInt (mean S st.nodes ρ u j)) :=
  assumeF_sound S _ st k truth d st' ok dag supp

/-- The parts of a table used by the lower-bound scan and endpoint walk. -/
structure Model (t : Table) (value : Nat → Int) : Prop where
  number : ∀ k n, t.number k = some n → value k = n
  isLength : ∀ k, t.isLength k = true → 0 ≤ value k
  step : ∀ k s, t.step k = some s → value k = applyStep s.op (value s.left) (value s.delta)
  facts : ∀ f ∈ t.facts, f.valid value

theorem bound_ok {t : Table} {value : Nat → Int} (model : Model t value) (k : Nat) (n : Int)
    (ok : t.bound k n = true) : n ≤ value k := by
  cases num : t.number k with
  | some c =>
    simpa [Table.bound, num, model.number _ _ num] using ok
  | none =>
    let start : Bounds := ⟨if t.isLength k then some 0 else none, false⟩
    have hstart : start.valid (value k) := by
      cases h : t.isLength k <;> simp [start, Bounds.valid, h]
      exact model.isLength k h
    apply scan_sound value _ model.number k start _ n hstart model.facts
    change (match t.number k with | some x => decide (n ≤ x) | none => _) = true at ok
    simp only [num] at ok
    let out := t.facts.foldl (Bounds.step t.number k) start
    change (out.lower.any _) = true at ok
    change out.accepts n
    cases lo : out.lower with
    | none => simp [lo] at ok
    | some v =>
      refine ⟨v, (by simp [lo]), ?_⟩
      simpa [lo, Bool.or_eq_true, Bool.and_eq_true, and_assoc] using ok

theorem movedR_moved (t : Table) (op : Direction) (old : Nat) :
    ∀ fuel new strict, movedR t op old fuel new strict = some true →
      moved t.step t.bound op old fuel new strict = true
  | 0, _, _, h => by simp [movedR] at h
  | fuel + 1, new, strict, h => by
    unfold movedR at h
    unfold moved
    by_cases eq : new = old
    · simp only [eq, if_true, Option.some.injEq] at h
      simp [eq, h]
    · simp only [eq, if_false] at h
      simp only [beq_iff_eq, eq, if_false]
      cases hs : t.step new with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        split at h
        next cond =>
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨cond.1, cond.2⟩, movedR_moved t op old fuel _ _ h⟩
        · cases h

theorem moved_ok {t : Table} {value : Nat → Int} (model : Model t value) {op : Direction} {old new : Nat}
    (ok : movedR t op old moveLimit new false = some true) : 0 < distance op (value old) (value new) :=
  strict_move value t.step t.bound op old new model.step (bound_ok model) (movedR_moved t op old _ _ _ ok)

theorem model_of (S : Sem V) {nodes : List Sym} {facts : List IndexedFact} (dag : Dag nodes) (ρ u : Nat → V)
    (valid : ∀ f ∈ facts, f.valid (fun k => S.asInt (mean S nodes ρ u k))) :
    Model (tableOf nodes facts) (fun k => S.asInt (mean S nodes ρ u k)) := by
  refine ⟨?_, ?_, ?_, valid⟩
  · intro k n h
    simp only [tableOf] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hk =>
      subst h
      simp [mean_at S dag hk, symMean, S.int_view]
  · intro k h
    simp only [tableOf] at h
    split at h <;> simp only [Bool.false_eq_true] at h
    next a hk =>
      simp only [mean_at S dag hk, symMean, S.len_view]
      exact Makoto.Seq.len_nonneg _
  · intro k s h
    simp only [tableOf] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next l dl hk =>
      subst h
      simp [mean_at S dag hk, symMean, S.add_view, applyStep]
    next l dl hk =>
      subst h
      simp [mean_at S dag hk, symMean, S.sub_view, applyStep]

theorem tableOf_number {nodes : List Sym} {facts : List IndexedFact} {k : Nat} {n : Int}
    (h : (tableOf nodes facts).number k = some n) : nodes[k]? = some (.int n) := by
  simp only [tableOf] at h
  split at h <;> simp_all

def rank (S : Sem V) [Inhabited V] : Measure → List V → Nat
  | .scalar i, a => (S.asInt (a.getD i default) + rankOffset).toNat
  | .interval h l, a => (S.asInt (a.getD h default) - S.asInt (a.getD l default) + rankOffset).toNat
  | .length i, a => (Makoto.Seq.len (S.asSeq (a.getD i default)) + rankOffset).toNat

theorem param_mean (S : Sem V) [Inhabited V] {c : Ctx} {pids e v : List Nat} {st : State} {ρ u : Nat → V}
    (inv : Inv c pids e v st) (hold : Holds S st ρ u) {i m : Nat} (hm : c.params[i]? = some m) :
    mean S st.nodes ρ u m = (pids.map ρ).getD i default := by
  have lt : i < pids.length := by
    rw [← inv.plen]; exact (List.getElem?_eq_some_iff.mp hm).1
  have env := inv.params i lt
  rw [hm] at env
  rw [hold.env _ _ env]
  simp [List.getD_eq_getElem?_getD, lt]

theorem arg_mean {ks : List Nat} {i a : Nat} (f : Nat → V) [Inhabited V] (h : ks[i]? = some a) :
    (ks.map f).getD i default = f a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]

theorem interval_finish (S : Sem V) {c : Ctx} {pids e v : List Nat} {st st'' : State} {hi lo m : Nat}
    (inv : Inv c pids e v st) (kh : Supp st.nodes v hi) (kl : Supp st.nodes v lo)
    (hr : intern st (.bin .sub hi lo) = (m, st''))
    (base : (ordered lo hi st''.facts || st''.table.bound m 0) = true) :
    Ext st st'' ∧ Dag st''.nodes ∧ st''.left = st.left ∧ st''.calls = st.calls ∧
      ∀ ρ u, Holds S st ρ u →
        0 ≤ S.asInt (mean S st.nodes ρ u hi) - S.asInt (mean S st.nodes ρ u lo) := by
  obtain ⟨x, inv', _, means⟩ := intern_sound S st (.bin .sub hi lo) inv (by simp)
    (by intro j mem; simp [Sym.children] at mem; rcases mem with rfl | rfl <;> assumption)
    (by intro id h; cases h)
  obtain ⟨_, left, calls, _⟩ := intern_ext st (.bin .sub hi lo)
  rw [hr] at x inv' means left calls
  refine ⟨x, inv'.dag, left, calls, ?_⟩
  intro ρ u hold
  have hold' := hold.ext S inv x (fun _ _ => rfl)
  have model := model_of S inv'.dag ρ u hold'.facts
  rcases Bool.or_eq_true_iff.mp base with o | b
  · have := ordered_sound _ lo hi _ hold.facts (by rw [← x.facts]; exact o)
    omega
  · have := bound_ok model _ _ b
    simp only [means ρ u, symMean, S.sub_view] at this
    exact this

/-- A successful call check strictly decreases the declaration's natural rank,
measured on the actual meanings of the argument keys. -/
theorem descent_sound (S : Sem V) [Inhabited V] {c : Ctx} {pids e v : List Nat} (st st' : State)
    (ks : List Nat) (ok : descent c st ks = some st') (inv : Inv c pids e v st)
    (hks : ∀ j ∈ ks, Supp st.nodes v j) :
    Ext st st' ∧ Dag st'.nodes ∧ st'.left = st.left ∧ st'.calls = st.calls ∧ ks.length = pids.length ∧
      ∀ ρ u, Holds S st ρ u →
        rank S c.measure (ks.map (mean S st.nodes ρ u)) < rank S c.measure (pids.map ρ) := by
  have paramKey : ∀ {j k : Nat}, c.params[j]? = some k → Supp st.nodes v k := by
    intro j k h
    exact inv.envKey _ _ ((inv.params j (by rw [← inv.plen]; exact
      (List.getElem?_eq_some_iff.mp h).1)).trans h)
  unfold descent at ok
  split at ok
  · cases ok
  next lenOk =>
  have klen : ks.length = pids.length := by rw [← inv.plen]; simpa using lenOk
  cases hmeasure : c.measure with
  | scalar i =>
    simp only [hmeasure] at ok
    cases hm : c.params[i]? with
    | none => simp [hm] at ok
    | some m =>
    cases ha : ks[i]? with
    | none => simp [hm, ha] at ok
    | some a =>
    simp only [hm, ha] at ok
    cases hnode : st.nodes[a]? with
    | none => simp [hnode] at ok
    | some sym =>
    cases sym with
    | bin op n dk =>
      cases op
      case div =>
        simp only [hnode] at ok
        by_cases good : n ≠ m ∨ (st.table.number dk).any (fun v => decide (minDivisor ≤ v)) = false
        · simp [good] at ok
        · rw [if_neg good] at ok
          by_cases base : st.table.bound m minDividend = true
          · simp only [base, if_true, Option.some.injEq] at ok
            subst ok
            refine ⟨Ext.refl _, inv.dag, rfl, rfl, klen, ?_⟩
            intro ρ u hold
            have model := model_of S inv.dag ρ u hold.facts
            simp only [not_or, Decidable.not_not, Bool.not_eq_false] at good
            obtain ⟨rfl, coef⟩ := good
            obtain ⟨dv, hd, two⟩ : ∃ dv, (st.table.number dk) = some dv ∧ minDivisor ≤ dv := by
              cases h : st.table.number dk <;> simp_all
            simp only [rank, rankOffset]
            rw [arg_mean _ ha, ← param_mean S inv hold hm, mean_at S inv.dag hnode]
            simp only [symMean, S.div_view]
            rw [model.number _ _ hd]
            exact Source.positive_quotient_descent _ _ (bound_ok model _ _ base) two
          · simp [base] at ok
      case sub =>
        simp only [hnode] at ok
        by_cases dec : (decide (n = m) && (st.table.number dk).any (fun v => decide (0 < v))) = true
        · rw [if_pos dec] at ok
          by_cases base : st.table.bound m minDecrementBase = true
          · simp only [base, if_true, Option.some.injEq] at ok
            subst ok
            refine ⟨Ext.refl _, inv.dag, rfl, rfl, klen, ?_⟩
            intro ρ u hold
            have model := model_of S inv.dag ρ u hold.facts
            simp only [Bool.and_eq_true, decide_eq_true_eq] at dec
            obtain ⟨rfl, coef⟩ := dec
            obtain ⟨ev, hev, pos⟩ : ∃ ev, st.table.number dk = some ev ∧ 0 < ev := by
              cases h : st.table.number dk <;> simp_all
            simp only [rank, rankOffset]
            rw [arg_mean _ ha, ← param_mean S inv hold hm, mean_at S inv.dag hnode]
            simp only [symMean, S.sub_view]
            rw [model.number _ _ hev]
            exact edge_decreases (.scalar _ _ (bound_ok model _ _ base) pos)
          · simp [base] at ok
        · rw [if_neg dec] at ok
          cases ok
      all_goals simp [hnode] at ok
    | _ => simp [hnode] at ok
  | interval high low =>
    simp only [hmeasure] at ok
    cases hhi : c.params[high]? with
    | none => simp [hhi] at ok
    | some hi =>
    cases hlo : c.params[low]? with
    | none => simp [hhi, hlo] at ok
    | some lo =>
    cases hnh : ks[high]? with
    | none => simp [hhi, hlo, hnh] at ok
    | some nh =>
    cases hnl : ks[low]? with
    | none => simp [hhi, hlo, hnh, hnl] at ok
    | some nl =>
    simp only [hhi, hlo, hnh, hnl] at ok
    cases hr : intern st (.bin .sub hi lo) with
    | mk m st'' =>
    simp only [hr] at ok
    have rankOf : ∀ ρ u, Holds S st ρ u →
        rank S (.interval high low) (ks.map (mean S st.nodes ρ u)) =
          (S.asInt (mean S st.nodes ρ u nh) - S.asInt (mean S st.nodes ρ u nl) + 1).toNat ∧
        rank S (.interval high low) (pids.map ρ) =
          (S.asInt (mean S st.nodes ρ u hi) - S.asInt (mean S st.nodes ρ u lo) + 1).toNat := by
      intro ρ u hold
      simp only [rank, rankOffset]
      rw [arg_mean _ hnh, arg_mean _ hnl, ← param_mean S inv hold hhi, ← param_mean S inv hold hlo]
      exact ⟨rfl, rfl⟩
    have finish : (if (ordered lo hi st''.facts || st''.table.bound m 0) = true then some st'' else none) = some st' →
        Ext st st' ∧ Dag st'.nodes ∧ st'.left = st.left ∧ st'.calls = st.calls ∧
          ∀ ρ u, Holds S st ρ u →
            0 ≤ S.asInt (mean S st.nodes ρ u hi) - S.asInt (mean S st.nodes ρ u lo) := by
      intro h
      by_cases base : (ordered lo hi st''.facts || st''.table.bound m 0) = true
      · rw [if_pos base, Option.some.injEq] at h
        subst h
        exact interval_finish S inv (paramKey hhi) (paramKey hlo) hr base
      · rw [if_neg base] at h
        cases h
    generalize hfirst : (if nl = lo then movedR st.table .sub hi moveLimit nh false else some false) = first at ok
    cases first with
    | none => cases ok
    | some b1 =>
    cases b1 with
    | true =>
      obtain ⟨x, dag, left, calls, base⟩ := finish ok
      refine ⟨x, dag, left, calls, klen, ?_⟩
      intro ρ u hold
      have model := model_of S inv.dag ρ u hold.facts
      obtain ⟨r1, r2⟩ := rankOf ρ u hold
      rw [r1, r2]
      have b := base ρ u hold
      by_cases same : nl = lo
      · rw [if_pos same] at hfirst
        subst same
        have mv := moved_ok model hfirst
        simp only [distance] at mv
        exact Makoto.Termination.embedLast ⟨b, by omega⟩
      · rw [if_neg same] at hfirst
        cases hfirst
    | false =>
      simp only at ok
      generalize hsecond : (if nh = hi then movedR st.table .add lo moveLimit nl false else some false) = second at ok
      cases second with
      | none => cases ok
      | some b2 =>
      cases b2 with
      | false => cases ok
      | true =>
        obtain ⟨x, dag, left, calls, base⟩ := finish ok
        refine ⟨x, dag, left, calls, klen, ?_⟩
        intro ρ u hold
        have model := model_of S inv.dag ρ u hold.facts
        obtain ⟨r1, r2⟩ := rankOf ρ u hold
        rw [r1, r2]
        have b := base ρ u hold
        by_cases same : nh = hi
        · rw [if_pos same] at hsecond
          subst same
          have mv := moved_ok model hsecond
          simp only [distance] at mv
          exact Makoto.Termination.embedLast ⟨b, by omega⟩
        · rw [if_neg same] at hsecond
          cases hsecond
  | length i =>
    simp only [hmeasure] at ok
    cases hs : c.params[i]? with
    | none => simp [hs] at ok
    | some s =>
    cases ha : ks[i]? with
    | none => simp [hs, ha] at ok
    | some a =>
    simp only [hs, ha] at ok
    cases hnode : st.nodes[a]? with
    | none => simp [hnode] at ok
    | some sym =>
    cases sym with
    | prefixS base start stop =>
      simp only [hnode] at ok
      cases hr : intern st (.len s) with
      | mk len st'' =>
      simp only [hr] at ok
      obtain ⟨x, inv', _, means⟩ := intern_sound S st (.len s) inv (by simp)
        (by intro j mem; simp [Sym.children] at mem; subst mem; exact paramKey hs)
        (by intro id h; cases h)
      obtain ⟨_, left, calls, _⟩ := intern_ext st (.len s)
      rw [hr] at x inv' means left calls
      by_cases shape : base ≠ s ∨ st''.table.number start ≠ some 0
      · rw [if_pos shape] at ok
        cases ok
      · rw [if_neg shape] at ok
        simp only [not_or, Decidable.not_not] at shape
        obtain ⟨rfl, zero⟩ := shape
        generalize hmv : movedR st''.table .sub len moveLimit stop false = mv at ok
        cases mv with
        | none => cases ok
        | some b =>
        cases b with
        | false => cases ok
        | true =>
        simp only at ok
        by_cases lenBound : st''.table.bound len minPrefixLength = true
        · rw [if_pos lenBound, Option.some.injEq] at ok
          subst ok
          refine ⟨x, inv'.dag, left, calls, klen, ?_⟩
          intro ρ u hold
          have hold' := hold.ext S inv x (fun _ _ => rfl)
          have model := model_of S inv'.dag ρ u hold'.facts
          have moved := moved_ok model hmv
          have length := bound_ok model _ _ lenBound
          have z := model.number _ _ zero
          obtain ⟨more, hm⟩ := x.nodes
          have same : ∀ j < st.nodes.length, mean S st''.nodes ρ u j = mean S st.nodes ρ u j := by
            intro j hj; rw [hm]; exact mean_extend S _ more ρ u u (fun _ _ => rfl) j hj
          have aLt : a < st.nodes.length := (hks a (List.mem_of_getElem? ha)).lt
          have kids := inv.dag a _ hnode
          simp only [Sym.children, List.mem_cons, List.not_mem_nil, or_false] at kids
          simp only [distance, means ρ u, symMean, S.len_view] at moved length
          rw [same stop (by have := kids stop (by simp); omega)] at moved
          rw [same start (by have := kids start (by simp); omega)] at z
          simp only [rank, rankOffset]
          rw [arg_mean _ ha, ← param_mean S inv hold hs, mean_at S inv.dag hnode]
          simp only [symMean, S.slice_view, z]
          apply Makoto.Termination.embedLast
          simp only [Makoto.Seq.len, Makoto.Seq.subrange, Int.toNat_zero, List.drop_zero,
            Nat.sub_zero, List.length_take, minPrefixLength] at *
          omega
        · rw [if_neg lenBound] at ok
          cases ok
    | _ => simp [hnode] at ok

end NativeProof.RecursiveSchemas
