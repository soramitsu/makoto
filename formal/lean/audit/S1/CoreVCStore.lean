import CoreVCValues

/-! Static allocation and realizability of a versioned store. The symbolic
path starts with *no* local bindings. Parameter allocation is a separate
induction and never admits fresh local values as caller assumptions. -/
namespace Makoto.S1.CoreVC
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {f : Schema.Func} {s : State} {p q : Cursor} {ρ : Env}
  {k : Scalar} {value : Option Term} {x : Int} {i : Nat}

theorem declaration (done : declare f p i k value = some q) :
    slot f i = some k ∧ ∃ name, q = push p i name k value := by
  cases d : f.locals[i]? with
  | none => simp [declare,d] at done
  | some decl =>
    by_cases ok : slot f i = some k
    · simp [declare,d,ok,guard] at done
      exact ⟨ok,_,done.symm⟩
    · simp [declare,d,guard,ok,failure] at done

theorem declared_scope (done : declare f p i k value = some q)
    (sc : Scoped p.path) (sv : ∀ t, value = some t → Within p.path.decls.length t) :
    p.path.decls <+: q.path.decls ∧ Scoped q.path := by
  obtain ⟨_,name,rfl⟩ := declaration done
  let n := p.path.decls.length
  have fresh : Within (n+1) (.var n) := Nat.lt_succ_self _
  have prior : ∀ t ∈ p.path.facts, Within (n+1) t :=
    fun t m => (sc.1 t m).mono (Nat.le_succ _)
  have eqs : ∀ t ∈ (value.map (Term.eq (.var n))).toList, Within (n+1) t := by
    intro t m
    cases h : value with
    | none => simp [h] at m
    | some v =>
      simp [h] at m
      subst t
      exact ⟨fresh,(sv _ h).mono (Nat.le_succ _)⟩
  refine ⟨List.prefix_append _ _,?_,?_⟩
  · intro t m
    simp only [push,List.length_append,List.length_singleton,List.mem_append] at m ⊢
    rcases m with (old | eq) | added
    · exact prior t old
    · exact eqs t eq
    · cases k with
      | flag => contradiction
      | num ty =>
        cases List.mem_singleton.mp added
        exact ⟨⟨trivial,fresh⟩,fresh,trivial⟩
  · intro j t m
    simp only [push,List.length_append,List.length_singleton] at m ⊢
    split at m
    · cases m; exact fresh
    · exact (sc.2 j t m).mono (Nat.le_succ _)

theorem declared_value (done : declare f p i k value = some q)
    (sc : Scoped p.path) (real : Realizes p.path s ρ)
    (val : ∀ v, value = some v → Within p.path.decls.length v ∧ v.val ρ = x)
    (range : k.fits x) :
    ∃ σ, Realizes q.path (Bridge.set s i x) σ ∧
      ∀ j, j < p.path.decls.length → ρ j = σ j := by
  obtain ⟨_,name,rfl⟩ := declaration done
  let n := p.path.decls.length
  let σ : Env := fun j => if j = n then x else ρ j
  have same : ∀ j, j < n → ρ j = σ j := fun j h => (if_neg (Nat.ne_of_lt h)).symm
  have fresh : (Term.var n).val σ = x := if_pos rfl
  have prior := real.stable sc same
  have eqs : Holds (value.map (Term.eq (.var n))).toList σ := by
    intro t m
    cases h : value with
    | none => simp [h] at m
    | some v =>
      simp [h] at m
      subst t
      obtain ⟨sv,hx⟩ := val v h
      rw [Term.holds,Term.val,if_pos]
      exact fresh.trans (hx.symm.trans (sv.stable same))
  refine ⟨σ,⟨FitsAt.append prior.1 ?_,?_,?_⟩,same⟩
  · cases k with
    | num => trivial
    | flag =>
      rw [Nat.zero_add]
      refine ⟨?_,trivial⟩
      change σ n = 0 ∨ σ n = 1
      rw [show σ n = x from fresh]
      exact range
  · intro t m
    simp only [push,List.mem_append] at m
    rcases m with (old | eq) | added
    · exact prior.2.1 _ old
    · exact eqs _ eq
    · cases k with
      | flag => contradiction
      | num ty =>
        cases List.mem_singleton.mp added
        apply fits_bound.mpr
        rw [fresh]
        exact range
  · intro j t m
    by_cases atI : j = i
    · subst j
      simp [push] at m
      subst t
      rw [Bridge.set,if_pos rfl,fresh]
    · rw [Bridge.set,if_neg atI]
      exact prior.2.2 _ _ (by simpa [push,atI] using m)

theorem parameters {indices : List Nat} (done : params f p indices = some q)
    (sc : Scoped p.path) (real : Realizes p.path s ρ) (frame : Frame f s)
    (haveArgs : ∀ i ∈ indices, ∃ x, s i = some x) :
    Scoped q.path ∧ ∃ σ, Realizes q.path s σ := by
  induction indices generalizing p ρ with
  | nil =>
    cases done
    exact ⟨sc,ρ,real⟩
  | cons i rest ih =>
    rw [params] at done
    obtain ⟨ty,src,more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨u,stored,next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨x,read⟩ := haveArgs i List.mem_cons_self
    obtain ⟨k,slotEq,range⟩ := frame i x read
    cases Option.some.inj (slotEq.symm.trans src)
    obtain ⟨σ,ok,_⟩ := declared_value stored sc real (fun _ h => nomatch h) range
    have idem : Bridge.set s i x = s := by
      funext j
      by_cases h : j = i <;> simp [Bridge.set,h,read]
    rw [idem] at ok
    exact ih next (declared_scope stored sc (fun _ h => nomatch h)).2 ok
      (fun j m => haveArgs j (List.mem_cons_of_mem _ m))

end Makoto.S1.CoreVC
