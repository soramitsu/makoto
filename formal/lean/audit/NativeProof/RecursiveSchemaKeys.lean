import audit.NativeProof.RecursiveSchemas

/-! Meanings of interned keys. A key denotes the value of its symbol applied
to the meanings of its children. Variables read the current binder values and
an unknown key reads a separate assignment `u`, which records the value of the
term that created that key. -/
namespace NativeProof.RecursiveSchemas
open Descent

variable {V : Type}

/-- Operations of the logic and the views used by the termination check.
The view laws are the standard meanings of Lean's `Int` operations, `Prop`
connectives and Makoto's sequence length and subrange. -/
structure Sem (V : Type) where
  intV : Int → V
  asInt : V → Int
  asSeq : V → List Int
  holds : V → Prop
  binop : Op → V → V → V
  notV : V → V
  lenV : V → V
  getV : V → V → V
  subV : V → V → V → V
  callee : Name → List V → V
  witness : V
  int_view : ∀ n, asInt (intV n) = n
  add_view : ∀ x y, asInt (binop .add x y) = asInt x + asInt y
  sub_view : ∀ x y, asInt (binop .sub x y) = asInt x - asInt y
  div_view : ∀ x y, asInt (binop .div x y) = asInt x / asInt y
  rel_view : ∀ op r x y, relation op = some r → (holds (binop op x y) ↔ Descent.holds r (asInt x) (asInt y))
  and_view : ∀ x y, holds (binop .and x y) ↔ holds x ∧ holds y
  not_view : ∀ x, holds (notV x) ↔ ¬holds x
  len_view : ∀ x, asInt (lenV x) = Makoto.Seq.len (asSeq x)
  slice_view : ∀ s a b, asSeq (subV s a b) = Makoto.Seq.subrange (asSeq s) (asInt a) (asInt b)

def symMean (S : Sem V) (ρ : Nat → V) (here : V) (m : Nat → V) : Sym → V
  | .var id => ρ id
  | .int n => S.intV n
  | .bin op a b => S.binop op (m a) (m b)
  | .not a => S.notV (m a)
  | .len a => S.lenV (m a)
  | .get a i => S.getV (m a) (m i)
  | .prefixS s a b => S.subV (m s) (m a) (m b)
  | .call n ks => S.callee n (ks.map m)
  | .unknown => here

def mean (S : Sem V) (nodes : List Sym) (ρ u : Nat → V) (k : Nat) : V :=
  match nodes[k]? with
  | some sym => symMean S ρ (u k) (fun j => if _h : j < k then mean S nodes ρ u j else u k) sym
  | none => u k
termination_by k

theorem symMean_congr (S : Sem V) {ρ ρ' : Nat → V} {here : V} {m m' : Nat → V} (sym : Sym)
    (vars : ∀ id, sym = .var id → ρ id = ρ' id) (kids : ∀ j ∈ sym.children, m j = m' j) :
    symMean S ρ here m sym = symMean S ρ' here m' sym := by
  cases sym <;> simp_all [symMean, Sym.children]
  case call n ks => exact congrArg _ (List.map_congr_left kids)

def Dag (nodes : List Sym) : Prop := ∀ (k : Nat) (sym : Sym), nodes[k]? = some sym → ∀ j ∈ sym.children, j < k

theorem mean_at (S : Sem V) {nodes : List Sym} (dag : Dag nodes) {k : Nat} {sym : Sym}
    (h : nodes[k]? = some sym) (ρ u : Nat → V) :
    mean S nodes ρ u k = symMean S ρ (u k) (mean S nodes ρ u) sym := by
  rw [mean, h]
  apply symMean_congr S sym (fun _ _ => rfl)
  intro j mem
  simp [dag k sym h j mem]

/-- Appending nodes and changing `u` at new keys preserves every old meaning. -/
theorem mean_extend (S : Sem V) (nodes more : List Sym) (ρ u u' : Nat → V)
    (agree : ∀ j < nodes.length, u' j = u j) :
    ∀ k < nodes.length, mean S (nodes ++ more) ρ u' k = mean S nodes ρ u k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    have get : (nodes ++ more)[k]? = nodes[k]? := List.getElem?_append_left hk
    rw [mean, mean, get, agree k hk]
    cases nodes[k]? with
    | none => rfl
    | some sym =>
      apply symMean_congr S sym (fun _ _ => rfl)
      intro j _
      by_cases lt : j < k
      · simp only [lt, dite_true]
        exact ih j lt (by omega)
      · simp [lt]

/-- The variables a key's meaning can depend on. -/
inductive Supp (nodes : List Sym) (vars : List Nat) : Nat → Prop
  | var {k id : Nat} : nodes[k]? = some (.var id) → id ∈ vars → Supp nodes vars k
  | node {k : Nat} {sym : Sym} : nodes[k]? = some sym → (∀ id, sym ≠ .var id) →
      (∀ j ∈ sym.children, Supp nodes vars j) → Supp nodes vars k

theorem Supp.lt {nodes : List Sym} {vars : List Nat} {k : Nat} (h : Supp nodes vars k) :
    k < nodes.length := by
  cases h with
  | var hk _ => exact (List.getElem?_eq_some_iff.mp hk).1
  | node hk _ _ => exact (List.getElem?_eq_some_iff.mp hk).1

theorem Supp.extend {nodes : List Sym} {vars : List Nat} (more : List Sym) {k : Nat}
    (h : Supp nodes vars k) : Supp (nodes ++ more) vars k := by
  induction h with
  | var hk mem => exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]) mem
  | node hk notVar _ ih =>
    exact .node (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]) notVar ih

theorem Supp.mono {nodes : List Sym} {vars vars' : List Nat} (sub : ∀ x ∈ vars, x ∈ vars') {k : Nat}
    (h : Supp nodes vars k) : Supp nodes vars' k := by
  induction h with
  | var hk mem => exact .var hk (sub _ mem)
  | node hk notVar _ ih => exact .node hk notVar ih

theorem Supp.children {nodes : List Sym} {vars : List Nat} {k : Nat} {sym : Sym}
    (h : Supp nodes vars k) (hk : nodes[k]? = some sym) : ∀ j ∈ sym.children, Supp nodes vars j := by
  cases h with
  | var hv _ =>
    rw [hv] at hk
    cases hk
    simp [Sym.children]
  | node hv _ kids =>
    rw [hv] at hk
    cases hk
    exact kids

/-- Binder values outside a key's support do not change its meaning. -/
theorem Supp.mean (S : Sem V) {nodes : List Sym} {vars : List Nat} {k : Nat}
    (h : Supp nodes vars k) {ρ ρ' : Nat → V} (agree : ∀ id ∈ vars, ρ id = ρ' id) (u : Nat → V) :
    RecursiveSchemas.mean S nodes ρ u k = RecursiveSchemas.mean S nodes ρ' u k := by
  induction h with
  | var hk mem => rw [RecursiveSchemas.mean, RecursiveSchemas.mean, hk]; exact agree _ mem
  | @node k sym hk notVar _ ih =>
    rw [RecursiveSchemas.mean, RecursiveSchemas.mean, hk]
    apply symMean_congr S sym (fun id h => absurd h (notVar id))
    intro j mem
    by_cases lt : j < k <;> simp [lt, ih j mem]

/-! The walk state relation. -/

structure Ext (st st' : State) : Prop where
  env : st'.env = st.env
  facts : st'.facts = st.facts
  nodes : ∃ more, st'.nodes = st.nodes ++ more

theorem Ext.refl (st : State) : Ext st st := ⟨rfl, rfl, ⟨[], by simp⟩⟩

theorem Ext.trans {a b c : State} (x : Ext a b) (y : Ext b c) : Ext a c := by
  obtain ⟨m, hm⟩ := x.nodes
  obtain ⟨n, hn⟩ := y.nodes
  exact ⟨y.env.trans x.env, y.facts.trans x.facts, ⟨m ++ n, by rw [hn, hm, List.append_assoc]⟩⟩

theorem Ext.length {a b : State} (x : Ext a b) : a.nodes.length ≤ b.nodes.length := by
  obtain ⟨m, hm⟩ := x.nodes
  rw [hm, List.length_append]
  omega

structure Inv (c : Ctx) (pids e v : List Nat) (st : State) : Prop where
  dag : Dag st.nodes
  envDom : ∀ id, (st.env id).isSome = true ↔ id ∈ e
  envKey : ∀ id k, st.env id = some k → Supp st.nodes v k
  factKey : ∀ f ∈ st.facts, Supp st.nodes v f.left ∧ Supp st.nodes v f.right
  plen : c.params.length = pids.length
  params : ∀ j (h : j < pids.length), st.env pids[j] = c.params[j]?
  pvars : ∀ p ∈ pids, p ∈ v

structure Holds (S : Sem V) (st : State) (ρ u : Nat → V) : Prop where
  env : ∀ id k, st.env id = some k → mean S st.nodes ρ u k = ρ id
  facts : ∀ f ∈ st.facts, f.valid (fun k => S.asInt (mean S st.nodes ρ u k))

theorem Inv.ext {c : Ctx} {pids e v : List Nat} {st st' : State} (inv : Inv c pids e v st)
    (x : Ext st st') (dag : Dag st'.nodes) : Inv c pids e v st' := by
  obtain ⟨more, hm⟩ := x.nodes
  refine ⟨dag, ?_, ?_, ?_, inv.plen, ?_, inv.pvars⟩
  · intro id; rw [x.env]; exact inv.envDom id
  · intro id k hk; rw [x.env] at hk; rw [hm]; exact (inv.envKey id k hk).extend more
  · intro f hf; rw [x.facts] at hf; rw [hm]
    exact ⟨(inv.factKey f hf).1.extend more, (inv.factKey f hf).2.extend more⟩
  · intro j h; rw [x.env]; exact inv.params j h

theorem Holds.ext (S : Sem V) {c : Ctx} {pids e v : List Nat} {st st' : State} {ρ u u' : Nat → V}
    (inv : Inv c pids e v st) (hold : Holds S st ρ u) (x : Ext st st')
    (agree : ∀ j < st.nodes.length, u' j = u j) : Holds S st' ρ u' := by
  obtain ⟨more, hm⟩ := x.nodes
  have same : ∀ k, Supp st.nodes v k → mean S st'.nodes ρ u' k = mean S st.nodes ρ u k := by
    intro k hk
    rw [hm]
    exact mean_extend S _ more ρ u u' agree k hk.lt
  constructor
  · intro id k hk
    rw [x.env] at hk
    rw [same k (inv.envKey id k hk)]
    exact hold.env id k hk
  · intro f hf
    rw [x.facts] at hf
    have row := hold.facts f hf
    simp only [IndexedFact.valid] at row ⊢
    rw [same _ (inv.factKey f hf).1, same _ (inv.factKey f hf).2]
    exact row

/-- Entering a scope that binds a fresh identifier keeps every invariant. -/
theorem Holds.bind (S : Sem V) {c : Ctx} {pids e v : List Nat} {st : State} {ρ u : Nat → V}
    (inv : Inv c pids e v st) (hold : Holds S st ρ u) (id : Nat) (x : V)
    (notVar : id ∉ v) (notEnv : st.env id = none) :
    Holds S st (fun i => if i = id then x else ρ i) u := by
  have agree : ∀ i ∈ v, ρ i = (fun i => if i = id then x else ρ i) i := by
    intro i mem
    have : i ≠ id := fun h => notVar (h ▸ mem)
    simp [this]
  constructor
  · intro i k hk
    rw [← (inv.envKey i k hk).mean S agree u, hold.env i k hk]
    have : i ≠ id := fun h => by rw [h, notEnv] at hk; cases hk
    simp [this]
  · intro f hf
    have row := hold.facts f hf
    simp only [IndexedFact.valid] at row ⊢
    rw [← (inv.factKey f hf).1.mean S agree u, ← (inv.factKey f hf).2.mean S agree u]
    exact row

theorem Inv.vars {c : Ctx} {pids e v v' : List Nat} {st : State} (inv : Inv c pids e v st)
    (sub : ∀ x ∈ v, x ∈ v') : Inv c pids e v' st :=
  ⟨inv.dag, inv.envDom, fun id k hk => (inv.envKey id k hk).mono sub,
    fun f hf => ⟨(inv.factKey f hf).1.mono sub, (inv.factKey f hf).2.mono sub⟩,
    inv.plen, inv.params, fun p hp => sub _ (inv.pvars p hp)⟩

/-! Interning. -/

theorem find_some {sym : Sym} : ∀ {xs : List Sym} {i : Nat}, find sym xs = some i → xs[i]? = some sym
  | [], _, h => by simp [find] at h
  | x :: xs, i, h => by
    simp only [find] at h
    by_cases eq : x = sym
    · simp only [eq, if_true, Option.some.injEq] at h
      subst h
      simp [eq]
    · simp only [eq, if_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using find_some hj

theorem intern_ext (st : State) (sym : Sym) : Ext st (intern st sym).2 ∧
    (intern st sym).2.left = st.left ∧ (intern st sym).2.calls = st.calls ∧
    (intern st sym).2.nodes[(intern st sym).1]? = some sym := by
  unfold intern
  split
  · split
    · next i hi => exact ⟨Ext.refl _, rfl, rfl, find_some hi⟩
    · exact ⟨⟨rfl, rfl, ⟨[sym], rfl⟩⟩, rfl, rfl, by simp⟩
  · exact ⟨⟨rfl, rfl, ⟨[sym], rfl⟩⟩, rfl, rfl, by simp⟩

/-- An unknown symbol always receives a new key. -/
theorem intern_unknown (st : State) :
    intern st .unknown = (st.nodes.length, {st with nodes := st.nodes ++ [.unknown]}) := by
  simp [intern, internsUnknown]

theorem intern_known (st : State) (sym : Sym) (ne : sym ≠ .unknown) :
    (intern st sym = (st.nodes.length, {st with nodes := st.nodes ++ [sym]})) ∨
      ((intern st sym).2 = st ∧ st.nodes[(intern st sym).1]? = some sym) := by
  unfold intern
  have : (internsUnknown || sym != .unknown) = true := by simp [ne]
  rw [if_pos this]
  split
  · next i hi => exact Or.inr ⟨rfl, find_some hi⟩
  · exact Or.inl rfl

theorem dag_push {nodes : List Sym} (dag : Dag nodes) (sym : Sym)
    (kids : ∀ j ∈ sym.children, j < nodes.length) : Dag (nodes ++ [sym]) := by
  unfold Dag
  intro k s hk j mem
  by_cases lt : k < nodes.length
  · rw [List.getElem?_append_left lt] at hk
    exact dag k s hk j mem
  · obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hk
    simp only [List.length_append, List.length_singleton] at bound
    have : k = nodes.length := by omega
    subst this
    simp at hk
    subst hk
    exact kids j mem

/-- A known symbol whose children have supported, valid meanings. -/
theorem intern_sound (S : Sem V) {c : Ctx} {pids e v : List Nat} (st : State) (sym : Sym)
    (inv : Inv c pids e v st) (ne : sym ≠ .unknown)
    (kids : ∀ j ∈ sym.children, Supp st.nodes v j) (varOk : ∀ id, sym = .var id → id ∈ v) :
    let r := intern st sym
    Ext st r.2 ∧ Inv c pids e v r.2 ∧ Supp r.2.nodes v r.1 ∧
      ∀ ρ u, mean S r.2.nodes ρ u r.1 = symMean S ρ (u r.1) (mean S st.nodes ρ u) sym := by
  intro r
  have supp : ∀ (nodes : List Sym) (k : Nat), nodes[k]? = some sym →
      (∀ j ∈ sym.children, Supp nodes v j) → Supp nodes v k := by
    intro nodes k hk ks
    cases sym with
    | var id => exact .var hk (varOk id rfl)
    | _ => exact .node hk (by intro id h; cases h) ks
  rcases intern_known st sym ne with fresh | ⟨same, hit⟩
  · have hr : r = (st.nodes.length, {st with nodes := st.nodes ++ [sym]}) := fresh
    have dag := dag_push inv.dag sym (fun j mem => (kids j mem).lt)
    have x : Ext st r.2 := by rw [hr]; exact ⟨rfl, rfl, ⟨[sym], rfl⟩⟩
    refine ⟨x, inv.ext x (by rw [hr]; exact dag), ?_, ?_⟩
    · rw [hr]
      exact supp _ _ (by simp) (fun j mem => (kids j mem).extend [sym])
    · intro ρ u
      rw [hr]
      simp only
      rw [mean_at S dag (by simp : (st.nodes ++ [sym])[st.nodes.length]? = some sym)]
      apply symMean_congr S sym (fun _ _ => rfl)
      intro j mem
      exact mean_extend S st.nodes [sym] ρ u u (fun _ _ => rfl) j (kids j mem).lt
  · have x : Ext st r.2 := by rw [same]; exact Ext.refl _
    refine ⟨x, by rw [same]; exact inv, ?_, ?_⟩
    · rw [same]; exact supp _ _ hit kids
    · intro ρ u
      rw [same, mean_at S inv.dag hit]

/-- A fresh unknown key can be given any value. -/
theorem intern_fresh (S : Sem V) {c : Ctx} {pids e v : List Nat} (st : State)
    (inv : Inv c pids e v st) :
    let r := intern st .unknown
    Ext st r.2 ∧ Inv c pids e v r.2 ∧ Supp r.2.nodes v r.1 ∧
      ∀ ρ u (val : V), Holds S st ρ u → ∃ u', (∀ j < st.nodes.length, u' j = u j) ∧
        Holds S r.2 ρ u' ∧ mean S r.2.nodes ρ u' r.1 = val := by
  intro r
  have hr : r = (st.nodes.length, {st with nodes := st.nodes ++ [.unknown]}) := intern_unknown st
  have dag := dag_push inv.dag .unknown (by simp [Sym.children])
  have x : Ext st r.2 := by rw [hr]; exact ⟨rfl, rfl, ⟨[.unknown], rfl⟩⟩
  refine ⟨x, inv.ext x (by rw [hr]; exact dag), ?_, ?_⟩
  · rw [hr]
    exact .node (sym := .unknown) (by simp) (by intro id h; cases h) (by simp [Sym.children])
  · intro ρ u val hold
    refine ⟨fun j => if j = st.nodes.length then val else u j, ?_, ?_, ?_⟩
    · intro j hj; simp [show j ≠ st.nodes.length by omega]
    · exact hold.ext S inv x (fun j hj => by simp [show j ≠ st.nodes.length by omega])
    · rw [hr]
      simp only
      rw [mean]
      simp [symMean]

end NativeProof.RecursiveSchemas
