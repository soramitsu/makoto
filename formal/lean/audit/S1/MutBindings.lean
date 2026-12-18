import MutPath

/-! The call boundary has two kinds of fresh variables. First introduce the
returned values, indexed by 0 for the result and k+1 for formal k. Then
allocate versions of the affected caller slots in local-id order. Neither
operation changes the meanings of earlier expressions. -/
namespace Makoto.S1.Mutable
open Bridge Owned Emit

abbrev Bindings := Cursor × Scope

def insert (b : Bindings) (k : Nat) (name : String) : Bindings :=
  let n := b.1.path.decls.length
  let d : String × Carrier := (name,.int)
  let path := {b.1.path with decls := b.1.path.decls ++ [d]}
  let supply := {b.1.supply with allocated := d :: b.1.supply.allocated}
  ((Cursor.mk path supply).learn [word (.var n)],
    fun i => if i = k then some (.var n) else b.2 i)

def expose (b : Bindings) (names : List (Nat × String)) : Bindings :=
  names.foldl (fun cur e => insert cur e.1 e.2) b

def Fresh (p q : Cursor) (ρ σ : Env) :=
  p.path.decls.length ≤ q.path.decls.length ∧ ∀ i, i < p.path.decls.length → ρ i = σ i

variable {p q r : Cursor} {ρ σ θ : Env} {s values : State} {ports : Scope}

theorem Fresh.trans (a : Fresh p q ρ σ) (b : Fresh q r σ θ) : Fresh p r ρ θ :=
  ⟨Nat.le_trans a.1 b.1,fun i hi => (a.2 i hi).trans (b.2 i (Nat.lt_of_lt_of_le hi a.1))⟩

def Linked (s values : State) (b : Bindings) (ρ : Env) :=
  Scoped b.1.path ∧ Realizes b.1.path s ρ ∧
    Bound b.2 b.1.path.decls.length ∧ Vars b.2 values ρ

private theorem insert_sound {k : Nat} {name : String} {x : Int}
    (h : Linked s values (p,ports) ρ) (slot : values k = some x) (w : wf x) :
    ∃ σ, Fresh p (insert (p,ports) k name).1 ρ σ ∧ Linked s values (insert (p,ports) k name) σ := by
  obtain ⟨sc,real,bound,vars⟩ := h
  let σ : Env := fun i => if i < p.path.decls.length then ρ i else x
  have same : ∀ i, i < p.path.decls.length → ρ i = σ i := fun _ hi => (if_pos hi).symm
  have prior := real.stable sc same
  have prev := vars.stable bound same
  have le := Nat.le_add_right p.path.decls.length 1
  simp only [insert,Cursor.learn,Linked,Fresh,Scoped,Realizes,Bound,Vars,
    List.length_append,List.length_singleton]
  refine ⟨σ,⟨le,same⟩,⟨?_,?_⟩,⟨prior.1.appendInt _,?_,prior.2.2⟩,?_,?_⟩
  · intro t m
    rcases List.mem_append.mp m with old | new
    · exact (sc.1 t old).mono le
    cases List.mem_singleton.mp new
    simp [word,Within]
  · exact fun i t hit => (sc.2 i t hit).mono le
  · intro t m
    rcases List.mem_append.mp m with old | new
    · exact prior.2.1 t old
    cases List.mem_singleton.mp new
    simpa [Term.holds,word,Term.val,σ,wf] using w
  · intro i t hit
    split at hit
    · cases hit
      simp [Within]
    · exact (bound i t hit).mono le
  · intro i t hit
    split at hit
    · rename_i eq
      cases hit
      simp [eq,Term.val,σ,slot,w]
    · exact prev i t hit

theorem expose_sound {names : List (Nat × String)}
    (h : Linked s values (p,ports) ρ)
    (ready : ∀ k name, (k,name) ∈ names → ∃ x, values k = some x ∧ wf x) :
    ∃ σ, Fresh p (expose (p,ports) names).1 ρ σ ∧ Linked s values (expose (p,ports) names) σ := by
  induction names generalizing p ports ρ with
  | nil => exact ⟨ρ,⟨Nat.le_refl _,fun _ _ => rfl⟩,h⟩
  | cons e more ih =>
    obtain ⟨k,name⟩ := e
    obtain ⟨x,slot,w⟩ := ready k name List.mem_cons_self
    obtain ⟨σ,ext,next⟩ := insert_sound (name := name) h slot w
    obtain ⟨θ,extra,last⟩ := ih next (fun i n m => ready i n (List.mem_cons_of_mem _ m))
    exact ⟨θ,ext.trans extra,last⟩


def renew (f : Fn) (p : Cursor) (i : Nat) : Option Cursor := do
  let (q,_,b) ← alloc p f.base i
  if b then none else some q

variable {f : Fn} {i : Nat} {x : Int}

private theorem renew_sound (sc : Scoped p.path) (real : Realizes p.path s ρ)
    (ok : renew f p i = some q) (x : Int) :
    ∃ σ, Fresh p q ρ σ ∧ Scoped q.path ∧ Realizes q.path (Bridge.set s i x) σ := by
  cases atI : f.base.locals[i]? with
  | none => simp [renew,alloc,atI] at ok
  | some slot =>
    cases b : slot.isBool <;> simp [renew,alloc,atI,b] at ok
    subst q
    let σ : Env := fun j => if j < p.path.decls.length then ρ j else x
    have same : ∀ j, j < p.path.decls.length → ρ j = σ j := fun _ hi => (if_pos hi).symm
    have prior := real.stable sc same
    have le := Nat.le_add_right p.path.decls.length 1
    simp only [Fresh,Scoped,Realizes,List.length_append,List.length_singleton]
    refine ⟨σ,⟨le,same⟩,⟨fun t m => (sc.1 t m).mono le,?_⟩,prior.1.appendInt _,prior.2.1,?_⟩
    · intro j t hit
      split at hit
      · cases hit
        simp [Within]
      · exact (sc.2 j t hit).mono le
    · intro j t hit
      split at hit
      · rename_i eq
        cases hit
        simp [Bridge.set,eq,Term.val,σ]
      · rename_i ne
        simpa [Bridge.set,ne] using prior.2.2 _ _ hit

theorem renew_all {targets : List Nat} {final : State}
    (sc : Scoped p.path) (real : Realizes p.path s ρ)
    (live : ∀ j ∈ targets, (final j).isSome = true)
    (same : ∀ j, j ∉ targets → s j = final j)
    (ok : targets.foldlM (renew f) p = some q) :
    ∃ σ, Fresh p q ρ σ ∧ Scoped q.path ∧ Realizes q.path final σ := by
  induction targets generalizing p s ρ with
  | nil =>
    cases Option.some.inj ok
    have eq : s = final := funext (fun j => same j (by simp))
    exact ⟨ρ,⟨Nat.le_refl _,fun _ _ => rfl⟩,sc,eq ▸ real⟩
  | cons j more ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨r,step,rest⟩ := ok
    obtain ⟨v,slot⟩ := Option.isSome_iff_exists.mp (live j List.mem_cons_self)
    obtain ⟨σ,ext,scope,fresh⟩ := renew_sound sc real step v
    have agree : ∀ k, k ∉ more → Bridge.set s j v k = final k := by
      intro k off
      by_cases eq : k = j
      · simp [Bridge.set,eq,slot]
      · rw [Bridge.set,if_neg eq,same k (by simp [eq,off])]
    obtain ⟨θ,extra,last⟩ := ih scope fresh (fun k m => live k (List.mem_cons_of_mem _ m)) agree rest
    exact ⟨θ,ext.trans extra,last⟩

end Makoto.S1.Mutable
