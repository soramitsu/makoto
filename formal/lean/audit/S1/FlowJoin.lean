import FlowPath

/-! Realizability of the actual branch join. Only the taken predecessor
needs a concrete execution. The other arm can contain inconsistent facts. -/
namespace Makoto.S1.Bridge.Emit

theorem shift_val {base gap : Nat} {ρ σ : Env}
    (same : ∀ i, ρ i = σ (if i < base then i else i + gap)) (t : Term) :
    (shift base gap t).val σ = t.val ρ := by
  induction t <;> simp only [shift,Term.val] <;> grind

theorem Within.shifted {base gap n k : Nat} {t : Term}
    (ok : Within n t) (room : n + gap ≤ k) : Within k (shift base gap t) := by
  induction t <;> simp only [Within] at ok <;> simp only [shift,Within] <;> grind

/-- A join allocates Int and Bool binders. Machine bounds on integer
slots are a separate invariant of the client, independent of merging. -/
def Carried (f : Proc) (s : State) : Prop :=
  ∀ i x, s i = some x → kind f i = some true → x = 0 ∨ x = 1

namespace Join

private abbrev Binders := List (String × Carrier)

private theorem split_fits {ρ : Env} {n : Nat} {xs ys : Binders}
    (ok : FitsAt ρ n (xs ++ ys)) : FitsAt ρ n xs ∧ FitsAt ρ (n + xs.length) ys := by
  induction xs generalizing n with
  | nil => exact ⟨trivial,ok⟩
  | cons x xs ih =>
    rw [show n + (x :: xs).length = n + 1 + xs.length by simp; omega]
    rcases x with ⟨_,_|_⟩
    · exact ih (n := n+1) ok
    · obtain ⟨l,r⟩ := ih (n := n+1) ok.2
      exact ⟨⟨ok.1,l⟩,r⟩

private theorem zero_fits {σ : Env} {n : Nat} {xs : Binders}
    (zero : ∀ i, n ≤ i → i < n + xs.length → σ i = 0) : FitsAt σ n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    have next := ih (n := n+1) (fun i lo hi => zero i (by omega) (by simp; omega))
    rcases x with ⟨_,_|_⟩
    · exact next
    · exact ⟨.inl (zero n (by omega) (by simp)),next⟩

private theorem shift_fits {ρ σ : Env} {n gap : Nat} {xs : Binders}
    (ok : FitsAt ρ n xs) (same : ∀ i, n ≤ i → ρ i = σ (i + gap)) :
    FitsAt σ (n + gap) xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    have next : FitsAt ρ (n+1) xs → FitsAt σ (n+gap+1) xs := by
      rw [show n+gap+1 = n+1+gap by omega]
      exact fun h => ih h (fun i lo => same i (by omega))
    rcases x with ⟨_,_|_⟩
    · exact next ok
    · exact ⟨same n (by omega) ▸ ok.1,next ok.2⟩

/-- Insert unused declarations on the inactive side with all bits clear.
No relation between valuations of the arms is needed. -/
private theorem arrange {bs l r : Binders} {ρ : Env} {yes no : Term}
    (left : bs <+: l) (right : bs <+: r)
    (taken : (yes.holds ρ ∧ ¬ no.holds ρ ∧ Fits l ρ) ∨
      (no.holds ρ ∧ ¬ yes.holds ρ ∧ Fits r ρ)) :
    ∃ σ, Fits (l ++ r.drop bs.length) σ ∧ (∀ i, i < bs.length → ρ i = σ i) ∧
      (yes.holds ρ → ∀ i, i < l.length → ρ i = σ i) ∧
      (no.holds ρ → ∀ i, ρ i = σ (if i < bs.length then i else i + (l.length - bs.length))) := by
  rcases taken with ⟨_,off,live⟩ | ⟨_,off,live⟩
  · let σ : Env := fun i => if i < l.length then ρ i else 0
    have same : ∀ i, i < l.length → ρ i = σ i := fun i hi => (if_pos hi).symm
    refine ⟨σ,FitsAt.append (live.stable same) (zero_fits ?_),
      fun i hi => same i (Nat.lt_of_lt_of_le hi left.length_le),fun _ => same,fun h => (off h).elim⟩
    intro i lo _
    exact if_neg (by omega)
  · obtain ⟨xs,rfl⟩ := left
    obtain ⟨ys,rfl⟩ := right
    simp only [List.drop_left,List.length_append,Nat.add_sub_cancel_left]
    let σ : Env := fun i => if i < bs.length then ρ i
      else if i < bs.length + xs.length then 0 else ρ (i-xs.length)
    have same : ∀ i, i < bs.length → ρ i = σ i := fun i hi => (if_pos hi).symm
    have later : ∀ i, bs.length ≤ i → ρ i = σ (i + xs.length) := by
      intro i lo
      simp [σ,show ¬i + xs.length < bs.length by omega, Nat.not_lt.mpr lo]
    refine ⟨σ,?_,same,fun h => (off h).elim,fun _ i => ?_⟩
    · obtain ⟨pre,suf⟩ := split_fits live
      have z : FitsAt σ (0 + bs.length) xs := by
        apply zero_fits
        intro i lo hi
        exact if_neg (by omega) |>.trans (if_pos (by omega))
      apply FitsAt.append (FitsAt.append (Fits.stable pre same) z)
      rw [List.length_append,← Nat.add_assoc]
      exact shift_fits suf (fun i lo => later i (by omega))
    · split
      · exact same i (by omega)
      · exact later i (by omega)

private def step (f : Proc) (l r : Scope) (yes no : Term) (t : Cursor) (i : Nat) :
    Option Cursor := do
  let some a := l i | return t
  let some b := r i | return t
  if a = b then
    let vars := fun j => if j = i then some a else t.path.vars j
    return { t with path := {t.path with vars} }
  let (u,v,_) ← alloc t f i
  return u.learn [.imp yes (.eq v a), .imp no (.eq v b)]

private def start (p : Path) (yes no : Term) (l r : Cursor) : Cursor :=
  let mark := p.facts.length + 1
  let rename := shift p.decls.length (l.path.decls.length - p.decls.length)
  let facts := p.facts ++ [.or yes no] ++
    (l.path.facts.drop mark).map (Term.imp yes) ++
    (r.path.facts.drop mark).map (fun q => Term.imp no (rename q))
  ⟨{ decls := l.path.decls ++ r.path.decls.drop p.decls.length, facts }, r.supply⟩

private def rightVars (p : Path) (l r : Cursor) : Scope := fun i =>
  (r.path.vars i).map (shift p.decls.length (l.path.decls.length - p.decls.length))

private theorem unfold_merge (f : Proc) (p : Path) (yes no : Term) (l r : Cursor) :
    merge f p yes no l r =
      (List.range f.locals.length).foldlM (step f l.path.vars (rightVars p l r) yes no)
        (start p yes no l r) := by rfl

private structure Incoming (l r : Scope) (yes no : Term) (s : State) (ρ : Env) (n : Nat) : Prop where
  y : Within n yes
  z : Within n no
  choice : yes.holds ρ ∨ no.holds ρ
  left : ∀ i a, l i = some a → Within n a ∧ (yes.holds ρ → s i = some (a.val ρ))
  right : ∀ i b, r i = some b → Within n b ∧ (no.holds ρ → s i = some (b.val ρ))

variable {l r : Scope} {yes no : Term} {s : State} {ρ σ : Env} {n k : Nat}

private theorem Incoming.grow (h : Incoming l r yes no s ρ n) (le : n ≤ k)
    (same : ∀ i, i < n → ρ i = σ i) : Incoming l r yes no s σ k := by
  have y : yes.holds σ ↔ yes.holds ρ := by simp only [Term.holds,h.y.stable same]
  have z : no.holds σ ↔ no.holds ρ := by simp only [Term.holds,h.z.stable same]
  refine ⟨h.y.mono le,h.z.mono le,by rw [y,z]; exact h.choice,?_,?_⟩
  · intro i a ha
    obtain ⟨sc,live⟩ := h.left i a ha
    exact ⟨sc.mono le,fun on => (live (y.mp on)).trans (congrArg some (sc.stable same))⟩
  · intro i b hb
    obtain ⟨sc,live⟩ := h.right i b hb
    exact ⟨sc.mono le,fun on => (live (z.mp on)).trans (congrArg some (sc.stable same))⟩

private theorem Incoming.value {i : Nat} {a b : Term} (h : Incoming l r yes no s ρ n)
    (la : l i = some a) (rb : r i = some b) :
    ∃ x, s i = some x ∧ (yes.holds ρ → x = a.val ρ) ∧ (no.holds ρ → x = b.val ρ) := by
  have left := (h.left i a la).2
  have right := (h.right i b rb).2
  rcases h.choice with y | z
  · exact ⟨_,left y,fun _ => rfl,fun on => Option.some.inj ((left y).symm.trans (right on))⟩
  · exact ⟨_,right z,fun on => Option.some.inj ((right z).symm.trans (left on)),fun _ => rfl⟩

private def bind (p : Path) (i : Nat) (v : Term) : Path :=
  { p with vars := fun j => if j = i then some v else p.vars j }

private theorem bind_scoped {p : Path} {i : Nat} {v : Term}
    (sc : Scoped p) (sv : Within p.decls.length v) : Scoped (bind p i v) := by
  refine ⟨sc.1,?_⟩
  · intro j t m
    change Within p.decls.length t
    by_cases eq : j = i
    · simp [bind,eq] at m
      exact m ▸ sv
    · exact sc.2 j t (by simpa [bind,eq] using m)

private theorem bind_ok {p : Path} {i : Nat} {v : Term}
    (sc : Scoped p) (ok : Realizes p s ρ)
    (sv : Within p.decls.length v) (live : s i = some (v.val ρ)) :
    Scoped (bind p i v) ∧ Realizes (bind p i v) s ρ := by
  refine ⟨bind_scoped sc sv,ok.1,ok.2.1,?_⟩
  · intro j t m
    by_cases eq : j = i
    · simp [bind,eq] at m
      rw [eq,← m]
      exact live
    · exact ok.2.2 j t (by simpa [bind,eq] using m)

private def fresh (p : Path) (name : String) (b : Bool) : Path :=
  {p with decls := p.decls ++ [(name, if b then .bool else .int)]}

private theorem fresh_ok {p : Path} {x : Int} {b : Bool} (name : String)
    (sc : Scoped p) (ok : Realizes p s ρ) (ty : b = true → x = 0 ∨ x = 1) :
    ∃ σ, Scoped (fresh p name b) ∧ Realizes (fresh p name b) s σ ∧
      σ p.decls.length = x ∧ ∀ i, i < p.decls.length → ρ i = σ i := by
  let σ : Env := fun i => if i = p.decls.length then x else ρ i
  have atNew : σ p.decls.length = x := if_pos rfl
  have same : ∀ i, i < p.decls.length → ρ i = σ i := fun i hi => (if_neg (by omega)).symm
  have le : p.decls.length ≤ (fresh p name b).decls.length := by simp [fresh]
  have keep := ok.stable sc same
  refine ⟨σ,⟨fun t m => (sc.1 t m).mono le,fun i t m => (sc.2 i t m).mono le⟩,
    ⟨FitsAt.append keep.1 ?_,keep.2⟩,atNew,same⟩
  cases b
  · trivial
  · exact ⟨by rw [Nat.zero_add,atNew]; exact ty rfl,trivial⟩

private def equations (p : Path) (yes no v a b : Term) : Path :=
  {p with facts := p.facts ++ [.imp yes (.eq v a), .imp no (.eq v b)]}

private theorem equations_scoped {p : Path} {v a b : Term}
    (sc : Scoped p) (sv : Within p.decls.length v)
    (y : Within p.decls.length yes) (z : Within p.decls.length no)
    (sa : Within p.decls.length a) (sb : Within p.decls.length b) :
    Scoped (equations p yes no v a b) := by
  refine ⟨?_,sc.2⟩
  intro t m
  simp [equations] at m
  rcases m with old | rfl | rfl
  · exact sc.1 t old
  · exact ⟨y,sv,sa⟩
  · exact ⟨z,sv,sb⟩

private theorem equations_ok {p : Path} {i : Nat} {v a b : Term}
    (sc : Scoped p) (ok : Realizes p s ρ)
    (arms : Incoming l r yes no s ρ p.decls.length) (la : l i = some a) (rb : r i = some b)
    (sv : Within p.decls.length v) (live : s i = some (v.val ρ)) :
    Scoped (equations p yes no v a b) ∧ Realizes (equations p yes no v a b) s ρ := by
  obtain ⟨sa,left⟩ := arms.left i a la
  obtain ⟨sb,right⟩ := arms.right i b rb
  refine ⟨equations_scoped sc sv arms.y arms.z sa sb,ok.1,?_,ok.2.2⟩
  · intro t m
    simp [equations] at m
    rcases m with old | rfl | rfl
    · exact ok.2.1 t old
    · have eq : yes.holds ρ → v.val ρ = a.val ρ :=
        fun on => Option.some.inj (live.symm.trans (left on))
      simp [Term.holds,Term.val] at eq ⊢
      exact eq
    · have eq : no.holds ρ → v.val ρ = b.val ρ :=
        fun on => Option.some.inj (live.symm.trans (right on))
      simp [Term.holds,Term.val] at eq ⊢
      exact eq

private def Sound (p q : Path) (s : State) (ρ : Env) : Prop :=
  p.decls <+: q.decls ∧ Scoped q ∧
    ∃ σ, Realizes q s σ ∧ (∀ i, i < p.decls.length → ρ i = σ i)

private theorem unchanged {p : Path} (sc : Scoped p) (ok : Realizes p s ρ) : Sound p p s ρ :=
  ⟨List.prefix_refl _,sc,ρ,ok,fun _ _ => rfl⟩

private theorem phi_ok {p : Path} {i : Nat} {a b : Term} {k : Bool} {x : Int}
    (name : String) (sc : Scoped p) (ok : Realizes p s ρ)
    (arms : Incoming l r yes no s ρ p.decls.length)
    (la : l i = some a) (rb : r i = some b) (slot : s i = some x) (ty : k = true → x = 0 ∨ x = 1) :
    Sound p (equations (bind (fresh p name k) i (.var p.decls.length))
      yes no (.var p.decls.length) a b) s ρ := by
  obtain ⟨σ,scope,real,here,same⟩ := fresh_ok name sc ok ty
  let v := Term.var p.decls.length
  have sv : Within (fresh p name k).decls.length v := by simp [v,Within,fresh]
  have live : s i = some (v.val σ) := by rw [slot]; exact congrArg some here.symm
  have le : p.decls.length ≤ (fresh p name k).decls.length := by simp [fresh]
  obtain ⟨scope',real'⟩ := bind_ok scope real sv live
  obtain ⟨scope'',real''⟩ := equations_ok scope' real' (arms.grow le same) la rb sv live
  exact ⟨List.prefix_append _ _,scope'',σ,real'',same⟩

private theorem step_sound {f : Proc} {t u : Cursor} {i : Nat}
    (frame : Carried f s) (sc : Scoped t.path) (ok : Realizes t.path s ρ)
    (arms : Incoming l r yes no s ρ t.path.decls.length)
    (done : step f l r yes no t i = some u) : Sound t.path u.path s ρ := by
  cases la : l i with
  | none =>
    simp [step,la] at done
    subst u
    exact unchanged sc ok
  | some a =>
    cases rb : r i with
    | none =>
      simp [step,la,rb] at done
      subst u
      exact unchanged sc ok
    | some b =>
      obtain ⟨x,slot,whenL,whenR⟩ := arms.value la rb
      by_cases eq : a = b
      · subst b
        simp [step,la,rb] at done
        subst u
        have live : s i = some (a.val ρ) := slot.trans (congrArg some (arms.choice.elim whenL whenR))
        obtain ⟨scope',real'⟩ := bind_ok sc ok (arms.left i a la).1 live
        exact ⟨List.prefix_refl _,scope',ρ,real',fun _ _ => rfl⟩
      · cases dst : f.locals[i]? with
        | none => simp [step,la,rb,eq,alloc,dst] at done
        | some d =>
          have bound : d.isBool = true → x = 0 ∨ x = 1 := by
            intro h
            exact frame i x slot (by simp [kind,dst,h])
          simp [step,la,rb,eq,alloc,dst] at done
          subst u
          exact phi_ok (spelling (t.supply.version i) d.origin) sc ok arms la rb slot bound

private theorem fold_sound {f : Proc} {t out : Cursor} {indices : List Nat}
    (frame : Carried f s) (sc : Scoped t.path) (ok : Realizes t.path s ρ)
    (arms : Incoming l r yes no s ρ t.path.decls.length)
    (done : indices.foldlM (step f l r yes no) t = some out) : Sound t.path out.path s ρ := by
  induction indices generalizing t ρ with
  | nil =>
    simp at done
    subst out
    exact unchanged sc ok
  | cons i rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨le,sc',σ,ok',same⟩ := step_sound frame sc ok arms first
    obtain ⟨more,scope,τ,real,agrees⟩ := ih sc' ok' (arms.grow le.length_le same) later
    exact ⟨le.trans more,scope,τ,real,
      fun j hj => (same j hj).trans (agrees j (Nat.lt_of_lt_of_le hj le.length_le))⟩

private structure Ready (l r : Scope) (yes no : Term) (n : Nat) : Prop where
  y : Within n yes
  z : Within n no
  left : ∀ i a, l i = some a → Within n a
  right : ∀ i b, r i = some b → Within n b

private theorem start_scoped {p : Path} {a b : Cursor}
    (ps : Scoped p) (ls : Scoped a.path) (rs : Scoped b.path)
    (ys : Within p.decls.length yes) (ns : Within p.decls.length no)
    (left : p.decls <+: a.path.decls) (right : p.decls <+: b.path.decls) :
    let q := (start p yes no a b).path
    Scoped q ∧ Ready a.path.vars (rightVars p a b) yes no q.decls.length := by
  let q := (start p yes no a b).path
  have pl := left.length_le
  have pr := right.length_le
  have nl : a.path.decls.length ≤ q.decls.length := by simp [q,start]
  have nr : b.path.decls.length + (a.path.decls.length - p.decls.length) ≤ q.decls.length := by
    simp only [q,start,List.length_append,List.length_drop]
    omega
  have np := Nat.le_trans pl nl
  refine ⟨⟨?_,by simp [start]⟩,ys.mono np,ns.mono np,?_,?_⟩
  · intro t mem
    simp only [start,List.mem_append,List.mem_singleton,List.mem_map] at mem
    rcases mem with ((old | rfl) | ⟨u,m,rfl⟩) | ⟨u,m,rfl⟩
    · exact (ps.1 t old).mono np
    · exact ⟨ys.mono np,ns.mono np⟩
    · exact ⟨ys.mono np,(ls.1 u (List.mem_of_mem_drop m)).mono nl⟩
    · exact ⟨ns.mono np,(rs.1 u (List.mem_of_mem_drop m)).shifted nr⟩
  · exact fun i t m => (ls.2 i t m).mono nl
  · intro i t m
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp m
    exact (rs.2 i u h).shifted nr

private theorem start_ok {p : Path} {a b : Cursor}
    (ps : Scoped p) (ls : Scoped a.path) (rs : Scoped b.path)
    (ys : Within p.decls.length yes) (ns : Within p.decls.length no)
    (left : p.decls <+: a.path.decls) (right : p.decls <+: b.path.decls)
    (prior : Holds p.facts ρ)
    (taken : (yes.holds ρ ∧ ¬ no.holds ρ ∧ Realizes a.path s ρ) ∨
      (no.holds ρ ∧ ¬ yes.holds ρ ∧ Realizes b.path s ρ)) :
    let q := (start p yes no a b).path
    Scoped q ∧ ∃ σ, Realizes q s σ ∧ (∀ i, i < p.decls.length → ρ i = σ i) ∧
      Incoming a.path.vars (rightVars p a b) yes no s σ q.decls.length := by
  let rename := shift p.decls.length (a.path.decls.length - p.decls.length)
  obtain ⟨scope,ready⟩ := start_scoped ps ls rs ys ns left right
  have tests : yes.holds ρ ∨ no.holds ρ := taken.imp And.left And.left
  have liveL : yes.holds ρ → Realizes a.path s ρ :=
    fun on => taken.elim (fun h => h.2.2) (fun h => (h.2.1 on).elim)
  have liveR : no.holds ρ → Realizes b.path s ρ :=
    fun on => taken.elim (fun h => (h.2.1 on).elim) (fun h => h.2.2)
  obtain ⟨σ,fit,same,sl,sr⟩ := arrange left right
    (yes := yes) (no := no) (ρ := ρ)
    (taken.imp (fun h => ⟨h.1,h.2.1,h.2.2.1⟩) (fun h => ⟨h.1,h.2.1,h.2.2.1⟩))
  have y : yes.holds σ ↔ yes.holds ρ := by simp only [Term.holds,ys.stable same]
  have z : no.holds σ ↔ no.holds ρ := by simp only [Term.holds,ns.stable same]
  have sel : yes.holds σ ∨ no.holds σ := tests.imp y.mpr z.mpr
  have guardL : ∀ t ∈ a.path.facts, yes.holds σ → t.holds σ := by
    intro t m on
    unfold Term.holds
    rw [← (ls.1 t m).stable (sl (y.mp on))]
    exact (liveL (y.mp on)).2.1 t m
  have guardR : ∀ t ∈ b.path.facts, no.holds σ → (rename t).holds σ := by
    intro t m on
    unfold Term.holds rename
    rw [shift_val (sr (z.mp on))]
    exact (liveR (z.mp on)).2.1 t m
  refine ⟨scope,σ,⟨fit,?_,by simp [start]⟩,same,ready.y,ready.z,sel,?_,?_⟩
  · intro t mem
    simp only [start,List.mem_append,List.mem_singleton,List.mem_map] at mem
    rcases mem with ((old | rfl) | ⟨u,m,rfl⟩) | ⟨u,m,rfl⟩
    · unfold Term.holds
      rw [← (ps.1 t old).stable same]
      exact prior t old
    · simp [Term.holds,Term.val] at sel ⊢
      exact sel.resolve_left
    · simp [Term.holds,Term.val]
      exact guardL u (List.mem_of_mem_drop m)
    · simp [Term.holds,Term.val]
      exact guardR u (List.mem_of_mem_drop m)
  · intro i t m
    refine ⟨ready.left i t m,?_⟩
    intro on
    rw [← (ls.2 i t m).stable (sl (y.mp on))]
    exact (liveL (y.mp on)).2.2 i t m
  · intro i t m
    refine ⟨ready.right i t m,?_⟩
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp m
    intro on
    rw [shift_val (sr (z.mp on))]
    exact (liveR (z.mp on)).2.2 i u h

private theorem Ready.grow (h : Ready l r yes no n) (le : n ≤ k) : Ready l r yes no k :=
  ⟨h.y.mono le,h.z.mono le,fun i t m => (h.left i t m).mono le,fun i t m => (h.right i t m).mono le⟩

private def Shape (l r : Scope) (yes no : Term) (t u : Cursor) :=
  u.supply.raised = t.supply.raised ∧ t.path.decls <+: u.path.decls ∧
    (Scoped t.path → Ready l r yes no t.path.decls.length → Scoped u.path)

private theorem same_shape (t : Cursor) : Shape l r yes no t t :=
  ⟨rfl,List.prefix_refl _,fun h _ => h⟩

private theorem step_shape {f : Proc} {t u : Cursor} {i : Nat}
    (done : step f l r yes no t i = some u) : Shape l r yes no t u := by
  cases la : l i with
  | none =>
    simp [step,la] at done
    subst u
    exact same_shape _
  | some a =>
    cases rb : r i with
    | none =>
      simp [step,la,rb] at done
      subst u
      exact same_shape _
    | some b =>
      by_cases eq : a = b
      · subst b
        simp [step,la,rb] at done
        subst u
        exact ⟨rfl,List.prefix_refl _,fun sc ready => bind_scoped sc (ready.left i _ la)⟩
      · cases dst : f.locals[i]? with
        | none => simp [step,la,rb,eq,alloc,dst] at done
        | some d =>
          simp [step,la,rb,eq,alloc,dst] at done
          subst u
          refine ⟨rfl,List.prefix_append _ _,fun sc ready => ?_⟩
          let name := spelling (t.supply.version i) d.origin
          let p := fresh t.path name d.isBool
          have le : t.path.decls.length ≤ p.decls.length := by simp [p,fresh]
          have sv : Within p.decls.length (.var t.path.decls.length) := by simp [p,fresh,Within]
          have new := ready.grow le
          have kept : Scoped p := ⟨fun v m => (sc.1 v m).mono le,fun j v m => (sc.2 j v m).mono le⟩
          exact equations_scoped (bind_scoped (i := i) kept sv) sv new.y new.z
            (new.left i _ la) (new.right i _ rb)

private theorem fold_shape {f : Proc} {t out : Cursor} {indices : List Nat}
    (done : indices.foldlM (step f l r yes no) t = some out) : Shape l r yes no t out := by
  induction indices generalizing t with
  | nil =>
    simp at done
    subst out
    exact same_shape _
  | cons i rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨r1,p1,s1⟩ := step_shape first
    obtain ⟨r2,p2,s2⟩ := ih later
    exact ⟨r2.trans r1,p1.trans p2,fun sc ready =>
      s2 (s1 sc ready) (ready.grow p1.length_le)⟩

end Join

/-- The emitted join has a realization for the actual state of either arm.
It preserves all prior binder values including the ones absent from the
resulting register file. The untaken arm needs only a scoped path and the
common declaration prefix. -/
theorem merge_carried {f : Proc} {p : Path} {yes no : Term} {l r out : Cursor}
    {s : State} {ρ : Env}
    (merged : merge f p yes no l r = some out)
    (ps : Scoped p) (ls : Scoped l.path) (rs : Scoped r.path)
    (ys : Within p.decls.length yes) (ns : Within p.decls.length no)
    (left : p.decls <+: l.path.decls) (right : p.decls <+: r.path.decls)
    (prior : Holds p.facts ρ) (frame : Carried f s)
    (taken : (yes.holds ρ ∧ ¬ no.holds ρ ∧ Realizes l.path s ρ) ∨
      (no.holds ρ ∧ ¬ yes.holds ρ ∧ Realizes r.path s ρ)) :
    Scoped out.path ∧ ∃ σ, Realizes out.path s σ ∧ ∀ i, i < p.decls.length → σ i = ρ i := by
  rw [Join.unfold_merge] at merged
  obtain ⟨sc,σ,real,same,arms⟩ := Join.start_ok ps ls rs ys ns left right prior taken
  obtain ⟨_,scope,τ,live,preserved⟩ := Join.fold_sound frame sc real arms merged
  refine ⟨scope,τ,live,fun i hi => ((same i hi).trans (preserved i ?_)).symm⟩
  simp only [Join.start,List.length_append]
  have := left.length_le
  omega

/-- Specialize the carrier-level result to the u32 control-flow fragment. -/
theorem merge_sound {f : Proc} {p : Path} {yes no : Term} {l r out : Cursor}
    {s : State} {ρ : Env}
    (merged : merge f p yes no l r = some out)
    (ps : Scoped p) (ls : Scoped l.path) (rs : Scoped r.path)
    (ys : Within p.decls.length yes) (ns : Within p.decls.length no)
    (left : p.decls <+: l.path.decls) (right : p.decls <+: r.path.decls)
    (prior : Holds p.facts ρ) (frame : Typed f s)
    (taken : (yes.holds ρ ∧ ¬ no.holds ρ ∧ Realizes l.path s ρ) ∨
      (no.holds ρ ∧ ¬ yes.holds ρ ∧ Realizes r.path s ρ)) :
    Scoped out.path ∧ ∃ σ, Realizes out.path s σ ∧ ∀ i, i < p.decls.length → σ i = ρ i := by
  refine merge_carried merged ps ls rs ys ns left right prior ?_ taken
  intro i x slot flag
  obtain ⟨b,ty,bound⟩ := frame i x slot
  cases Option.some.inj (ty.symm.trans flag)
  exact bound

theorem merge_raised {f : Proc} {p : Path} {yes no : Term} {l r out : Cursor}
    (done : merge f p yes no l r = some out) :
    out.supply.raised = r.supply.raised := by
  rw [Join.unfold_merge] at done
  exact (Join.fold_shape done).1

theorem merge_prefix {f : Proc} {p : Path} {yes no : Term} {l r out : Cursor}
    (done : merge f p yes no l r = some out)
    (left : p.decls <+: l.path.decls) : p.decls <+: out.path.decls := by
  rw [Join.unfold_merge] at done
  exact left.trans ((List.prefix_append _ _).trans (Join.fold_shape done).2.1)

theorem merge_scoped {f : Proc} {p : Path} {yes no : Term} {l r out : Cursor}
    (done : merge f p yes no l r = some out)
    (ps : Scoped p) (ls : Scoped l.path) (rs : Scoped r.path)
    (ys : Within p.decls.length yes) (ns : Within p.decls.length no)
    (left : p.decls <+: l.path.decls) (right : p.decls <+: r.path.decls) :
    Scoped out.path := by
  rw [Join.unfold_merge] at done
  obtain ⟨scope,ready⟩ := Join.start_scoped ps ls rs ys ns left right
  exact (Join.fold_shape done).2.2 scope ready

/-- Both arms use binder zero. The right one is live while the left has an
inconsistent fact and a one-sided definition. The join must introduce a
new version, reject a stale value, and forget the one-sided definition. -/
theorem merge_collision_control :
    let f : Proc := ⟨"branch",[⟨.temp 0,false⟩,⟨.temp 1,false⟩],0,[],[],.skip,none⟩
    let l : Path := ⟨fun _ => some (.var 0),[("left",.int)],[.truth false,.truth false]⟩
    let r : Path := ⟨fun i => if i = 0 then some (.var 0) else none,
      [("right",.int)],[.truth true,.eq (.var 0) (.int 7)]⟩
    ∃ out, merge f {} (.truth false) (.truth true) ⟨l,{}⟩ ⟨r,{}⟩ = some out ∧
      out.path.vars 0 = some (.var 2) ∧ out.path.vars 1 = none ∧
      Holds out.path.facts (fun i => if i = 0 then 0 else 7) ∧
      ¬ Holds out.path.facts (fun i => if i = 1 then 7 else 0) ∧
      ∀ ρ, Holds out.path.facts ρ → ρ 2 = 7 := by
  intro f l r
  let out := (merge f {} (.truth false) (.truth true) ⟨l,{}⟩ ⟨r,{}⟩).getD {}
  have shape : out.path.facts = [
      .or (.truth false) (.truth true),
      .imp (.truth false) (.truth false),
      .imp (.truth true) (.eq (.var 1) (.int 7)),
      .imp (.truth false) (.eq (.var 2) (.var 0)),
      .imp (.truth true) (.eq (.var 2) (.var 1))] := rfl
  refine ⟨out,rfl,rfl,rfl,?_⟩
  rw [shape]
  simp [Holds,Term.holds,Term.val]
  omega

end Makoto.S1.Bridge.Emit
