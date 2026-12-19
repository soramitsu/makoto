import FlowPath

/-! A cut keeps the incoming facts as history, then refreshes each
initialized, written slot once. Newly allocated binders stand for the
arbitrary pre-head state, without imposing those old facts on the new
values. -/
namespace Makoto.S1.Bridge.Emit

variable {p q : Cursor} {s : State} {ρ : Env} {f : Proc} {i : Nat} {v : Int}

private theorem fits_bound {b : Bool} (ok : fits b v) : wf v := by
  cases b
  · exact ok
  · change v = 0 ∨ v = 1 at ok
    rcases ok with rfl|rfl <;> decide

theorem refresh (ready : Scoped p.path) (old : Realizes p.path s ρ)
    {b : Bool} (slot : kind f i = some b) (typed : fits b v)
    (update : write p f i none = some q) :
    p.path.decls.length ≤ q.path.decls.length ∧ Scoped q.path ∧
    (∀ j, (q.path.vars j).isSome → j = i ∨ (p.path.vars j).isSome) ∧
    ∃ σ, Realizes q.path (set s i v) σ ∧ ∀ j, j < p.path.decls.length → σ j = ρ j := by
  simp only [kind,Option.map_eq_some_iff] at slot
  obtain ⟨d,mem,rfl⟩ := slot
  let n := p.path.decls.length
  let σ : Env := fun j => if j = n then v else ρ j
  have stable : ∀ j, j < n → ρ j = σ j := fun j h => by simp [σ, Nat.ne_of_lt h]
  have prior := old.stable ready stable
  have fresh : σ n = v := if_pos rfl
  have keep : ∀ j, j < n → σ j = ρ j := fun j h => (stable j h).symm
  have facts : ∀ t ∈ p.path.facts, Within (n+1) t :=
    fun t m => (ready.1 _ m).mono (Nat.le_succ n)
  let vars : Scope := fun j => if j = i then some (.var n) else p.path.vars j
  have regs : ∀ j t, vars j = some t → Within (n+1) t := by
    intro j t h
    by_cases eq : j = i
    · simp [vars,eq] at h
      subst t
      exact Nat.lt_succ_self n
    · exact (ready.2 _ _ (by simpa [vars,eq] using h : p.path.vars j = some t)).mono (Nat.le_succ n)
  have live : ∀ j, (vars j).isSome → j = i ∨ (p.path.vars j).isSome := by
    intro j
    by_cases eq : j = i <;> simp [vars,eq]
  have agrees : ∀ j t, vars j = some t → set s i v j = some (t.val σ) := by
    intro j t h
    by_cases eq : j = i
    · simp [vars,eq] at h
      subst t
      simp [set,eq,Term.val,fresh]
    · simp only [set,if_neg eq]
      apply prior.2.2
      simpa [vars,eq] using h
  have wordScope : Within (n+1) (word (.var n)) := by simp [word,Within]
  have wordTrue : (word (.var n)).holds σ := by
    simpa [Term.holds,Term.val,word,fresh,wf] using fits_bound typed
  let name := spelling (p.supply.version i) d.origin
  have appended : Fits (p.path.decls ++ [(name,if d.isBool then .bool else .int)]) σ := by
    apply FitsAt.append prior.1
    cases heq : d.isBool <;> simp [FitsAt,← show n = p.path.decls.length from rfl,fresh]
    simpa [fits,heq] using typed
  simp [write,alloc,mem,Cursor.learn] at update
  subst q
  cases h : d.isBool <;> simp only [h, Bool.false_eq_true, ↓reduceIte, Scoped, List.length_append,
    List.length_cons,List.length_nil] at appended ⊢
  · refine ⟨Nat.le_succ _,⟨?_,regs⟩,live,σ,⟨appended,?_,agrees⟩,keep⟩
    · intro t m
      rcases List.mem_append.mp m with a | b
      · exact facts _ a
      · cases List.mem_singleton.mp b; exact wordScope
    · intro t m
      rcases List.mem_append.mp m with a | b
      · exact prior.2.1 _ a
      · cases List.mem_singleton.mp b; exact wordTrue
  · exact ⟨Nat.le_succ _,⟨facts,regs⟩,live,σ,⟨appended,prior.2.1,agrees⟩,keep⟩

private def renew (f : Proc) (edited : Nat → Bool) (p : Cursor) (i : Nat) :=
  if edited i then write p f i none else some p

private theorem refresh_all {u : State} {edited : Nat → Bool} {is : List Nat}
    (ready : Scoped p.path) (old : Realizes p.path s ρ)
    (typed : Typed f u) (live : ∀ i, edited i → ∃ v, u i = some v)
    (frame : ∀ i, (p.path.vars i).isSome → s i ≠ u i → i ∈ is ∧ edited i)
    (update : is.foldlM (renew f edited) p = some q) :
    Scoped q.path ∧ ∃ σ, Realizes q.path u σ ∧ ∀ i, i < p.path.decls.length → σ i = ρ i := by
  induction is generalizing p s ρ with
  | nil =>
    cases Option.some.inj update
    refine ⟨ready,ρ,⟨old.1,old.2.1,?_⟩,fun _ _ => rfl⟩
    intro i t m
    have eq : s i = u i := by
      apply Classical.byContradiction
      intro h
      exact List.not_mem_nil (frame i (by simp [m]) h).1
    rw [← eq]
    exact old.2.2 _ _ m
  | cons i rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind,Option.bind_eq_some_iff] at update
    obtain ⟨r,step,more⟩ := update
    unfold renew at step
    split at step
    next edit =>
      obtain ⟨v,hv⟩ := live i edit
      obtain ⟨b,slot,bound⟩ := typed i v hv
      obtain ⟨size,scope,kept,σ,real,ext⟩ := refresh ready old slot bound step
      have next : ∀ j, (r.path.vars j).isSome → set s i v j ≠ u j → j ∈ rest ∧ edited j := by
        intro j seen diff
        have ne : j ≠ i := by rintro rfl; simp [set,hv] at diff
        rw [set,if_neg ne] at diff
        have h := frame j ((kept j seen).resolve_left ne) diff
        exact ⟨(List.mem_cons.mp h.1).resolve_left ne,h.2⟩
      obtain ⟨done,τ,final,still⟩ := ih scope real next more
      exact ⟨done,τ,final,fun j h => (still j (Nat.lt_of_lt_of_le h size)).trans (ext j h)⟩
    next skip =>
      cases Option.some.inj step
      refine ih ready old ?_ more
      intro j seen diff
      obtain ⟨mem,edit⟩ := frame j seen diff
      exact ⟨(List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction),edit⟩

-- Every typed pre-head valuation satisfying the frame can be used.
-- In particular the new value of a modified local need not equal its
-- value on entry, even when its old binder occurs in a retained fact.
theorem cutBy_sound {mark : Nat → Bool} {u : State}
    (ready : Scoped p.path) (old : Realizes p.path s ρ)
    (typed : Typed f u)
    (live : ∀ i, (p.path.vars i).isSome → ∃ v, u i = some v)
    (frame : ∀ i, (p.path.vars i).isSome → s i ≠ u i → mark i)
    (update : cutBy f p mark = some q) :
    Scoped q.path ∧ ∃ σ, Realizes q.path u σ ∧ ∀ i, i < p.path.decls.length → σ i = ρ i := by
  let edited := fun i => mark i && (p.path.vars i).isSome
  apply refresh_all (edited := edited) (is := List.range f.locals.length) ready old typed _ _ update
  · intro i changed
    exact live i (Bool.and_eq_true_iff.mp changed).2
  · intro i seen diff
    obtain ⟨v,hv⟩ := live i seen
    obtain ⟨b,slot,_⟩ := typed i v hv
    obtain ⟨x,member,_⟩ := Option.map_eq_some_iff.mp slot
    exact ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp member).choose,
      Bool.and_eq_true_iff.mpr ⟨frame i seen diff,seen⟩⟩

theorem cut_sound {head body : Stmt} {u : State}
    (ready : Scoped p.path) (old : Realizes p.path s ρ)
    (typed : Typed f u)
    (live : ∀ i, (p.path.vars i).isSome → ∃ v, u i = some v)
    (frame : ∀ i, (p.path.vars i).isSome → s i ≠ u i → writes i head || writes i body)
    (update : cut f p head body = some q) :
    Scoped q.path ∧ ∃ σ, Realizes q.path u σ ∧ ∀ i, i < p.path.decls.length → σ i = ρ i :=
  cutBy_sound (mark := fun i => writes i head || writes i body) ready old typed live frame update

end Makoto.S1.Bridge.Emit
