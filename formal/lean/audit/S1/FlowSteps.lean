import FlowModel

/-! Ordinary statements of the word fragment. New register versions receive
the concrete result. Only the original cursor may justify overflow checks
and assertions. -/
namespace Makoto.S1.Bridge.Total
open Emit

variable {ds : Table} {f : Proc} {id site dst : Nat} {a b : Arg} {op : Bin}
    {p out : Cursor} {v : Term} {s : State} {ρ : Env} {x : Int} {k : Bool}

/-- A write extends the valuation at its new binder and leaves the entire
old prefix unchanged, including any shadowed version of the destination. -/
theorem write_value (done : write p f dst (some v) = some out)
    (sc : Scoped p.path) (real : Realizes p.path s ρ) (sv : Within p.path.decls.length v)
    (slot : kind f dst = some k) (valid : fits k x) (value : v.val ρ = x) :
    ∃ σ, Realizes out.path (set s dst x) σ ∧ ∀ j, j < p.path.decls.length → ρ j = σ j := by
  obtain ⟨d,mem,rfl⟩ := Option.map_eq_some_iff.mp slot
  let n := p.path.decls.length
  let σ : Env := fun j => if j = n then x else ρ j
  have same : ∀ j, j < n → ρ j = σ j := fun j h => (if_neg (Nat.ne_of_lt h)).symm
  have prior := real.stable sc same
  have fresh : σ n = x := if_pos rfl
  have value' := (sv.stable same).symm.trans value
  have equality : (Term.eq (.var n) v).holds σ := by simp [Term.holds,Term.val,fresh,value']
  have learned : Holds (p.path.facts ++ [.eq (.var n) v]) σ := by
    intro t m
    rcases List.mem_append.mp m with old | one
    · exact prior.2.1 _ old
    · cases List.mem_singleton.mp one
      exact equality
  have regs : ∀ j t, (if j = dst then some (Term.var n) else p.path.vars j) = some t →
      set s dst x j = some (t.val σ) := by
    intro j t m
    by_cases eq : j = dst
    · simp [eq] at m
      subst t
      simp [set,eq,Term.val,fresh]
    · rw [set,if_neg eq]
      exact prior.2.2 _ _ (by simpa [eq] using m)
  cases h : d.isBool <;> simp [write,alloc,mem,h,Cursor.learn] at done <;> subst out
  · have wordOk : (word (.var n)).holds σ := by
      simpa [word,Term.holds,Term.val,fresh,wf] using (show wf x by simpa [fits,h] using valid)
    refine ⟨σ,⟨prior.1.appendInt _,?_,regs⟩,same⟩
    intro t m
    simp at m
    rcases m with old | rfl | rfl
    · exact prior.2.1 _ old
    · exact equality
    · exact wordOk
  · refine ⟨σ,⟨FitsAt.append prior.1 ?_,learned,regs⟩,same⟩
    rw [Nat.zero_add]
    exact ⟨fresh.symm ▸ (show x = 0 ∨ x = 1 by simpa [fits,h] using valid),trivial⟩

private theorem typed_store (typed : Typed f s) (slot : kind f dst = some k)
    (ok : fits k x) : Typed f (set s dst x) := by
  intro i y h
  by_cases eq : i = dst
  · simp [set,eq] at h
    subst y
    exact ⟨k,eq.symm ▸ slot,ok⟩
  · exact typed i y (by simpa [set,eq] using h)

private theorem raised_claim {label : String}
    (valid : Proved (p.raise f site label v).supply)
    (real : Realizes p.path s ρ) : v.holds ρ := by
  unfold Proved Cursor.raise at valid
  rw [List.map_append] at valid
  exact valid _ (List.mem_append_right _ List.mem_cons_self) ρ real.1 real.2.1

private theorem literal_good {path : Path} (typed : Typed f s) (real : Realizes path s ρ)
    (lit : Literal a) (arg : argument path a = some v) :
    good f s a ((argKind f a).getD false) := by
  cases a with
  | num => exact ⟨rfl,rfl,lit⟩
  | flag b => cases b <;> simp [good,initialized,argKind,fits,read]
  | reg i =>
    have assigned := real.2.2 i v arg
    obtain ⟨b,ty,bound⟩ := typed _ _ assigned
    simp [good,initialized,argKind,ty,read,assigned,bound]

private theorem word_good {path : Path} (typed : Typed f s) (real : Realizes path s ρ)
    (wordArg : WordArg f a) (arg : argument path a = some v) : good f s a false := by
  have lit : Literal a := by cases a <;> first | trivial | exact wordArg
  have ty : argKind f a = some false := by cases a <;> first | contradiction | rfl | exact wordArg
  have ok := literal_good typed real lit arg
  rw [ty] at ok
  exact ok

private theorem write_prior (done : write p f dst (some v) = some out)
    (ok : Proved out.supply) : Proved p.supply := by
  cases h : f.locals[dst]? with
  | none => simp [write,alloc,h] at done
  | some d =>
    cases flag : d.isBool <;> simp [write,alloc,h,flag] at done <;> subst out <;> exact ok

private def resultTerm (op : Bin) (l r : Term) : Term :=
  if outputKind op then .decide (opTerm op l r) else opTerm op l r

private theorem binary_parts {exit : Option Path} {u : Supply}
    (done : run ds f (.binary site dst op a b) p = some (exit,u)) (ok : Proved u)
    (real : Realizes p.path s ρ) :
    ∃ l r t q, argument p.path a = some l ∧ argument p.path b = some r ∧
      t.path = p.path ∧ write t f dst (some (resultTerm op l r)) = some q ∧
      exit = some q.path ∧ (outputKind op = false → (word (opTerm op l r)).holds ρ) := by
  cases op <;>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at done <;>
    obtain ⟨l,la,r,rb,q,stored,rfl,rfl⟩ := done
  all_goals
    refine ⟨l,r,_,q,la,rb,?_,stored,rfl,?_⟩
    · rfl
    · first | intro _; exact raised_claim (write_prior stored ok) real | simp [outputKind]

private theorem computed {l r : Term}
    (bound : outputKind op = false → (word (opTerm op l r)).holds ρ) :
    (resultTerm op l r).val ρ = compute op (l.val ρ) (r.val ρ) ∧
    fits (outputKind op) (compute op (l.val ρ) (r.val ρ)) := by
  cases op <;>
    simp [resultTerm,outputKind,word,Term.holds,opTerm,Term.val,fits,wf,compute] at bound ⊢ <;> grind

theorem models_skip : Models ds id f .skip := by
  intro p exit u s old ρ done _ _ typed same real
  cases done
  apply simple (caller := (id,old)) (stmt := .skip) trivial
  exact ⟨typed,same,_,ρ,rfl,real,fun _ _ => rfl⟩

theorem models_put (legal : Static ds id f (.put site dst a)) :
    Models ds id f (.put site dst a) := by
  intro p exit u s old ρ done _ sc typed same real
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at done
  obtain ⟨term,arg,q,stored,rfl,rfl⟩ := done
  have goodArg := literal_good typed real legal.2.2 arg
  have slot := legal.2.1.trans goodArg.2.1
  obtain ⟨σ,live,keep⟩ := write_value stored sc real (argument_scoped sc arg) slot goodArg.2.2
    (argument_value real arg).2
  apply simple (caller := (id,old)) (stmt := .put site dst a) trivial
  rw [wp_put]
  exact ⟨⟨legal.2.1,goodArg⟩,typed_store typed slot goodArg.2.2,same.set legal.1,_,σ,rfl,live,keep⟩

theorem models_binary (legal : Static ds id f (.binary site dst op a b)) :
    Models ds id f (.binary site dst op a b) := by
  intro p exit u s old ρ done valid sc typed same real
  obtain ⟨l,r,t,q,la,rb,path,stored,rfl,bound⟩ := binary_parts done valid real
  have left := word_good typed real legal.2.2.1 la
  have right := word_good typed real legal.2.2.2 rb
  have needed : inputKind f a op = false := by cases op <;> simp [inputKind,left.2.1]
  have inputs : binaryInputs f s dst op a b :=
    ⟨legal.2.1,needed.symm ▸ left,needed.symm ▸ right⟩
  obtain ⟨value,fit⟩ := computed bound
  rw [(argument_value real la).2,(argument_value real rb).2] at fit value
  have sv : Within p.path.decls.length (resultTerm op l r) := by
    cases op <;> exact ⟨argument_scoped sc la,argument_scoped sc rb⟩
  obtain ⟨σ,live,keep⟩ := write_value stored (path.symm ▸ sc) (path.symm ▸ real)
    (path.symm ▸ sv) legal.2.1 fit value
  rw [path] at keep
  apply simple (caller := (id,old)) (stmt := .binary site dst op a b) trivial
  rw [wp_binary]
  exact ⟨⟨inputs,fit⟩,typed_store typed legal.2.1 fit,same.set legal.1,_,σ,rfl,live,keep⟩

theorem models_check {q : Formula} : Models ds id f (.check site q) := by
  intro p exit u s old ρ done valid _ typed same real
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at done
  obtain ⟨claim,arg,rfl,rfl⟩ := done
  have proved := raised_claim valid real
  obtain ⟨defn,value⟩ := expr_sound (v := none) (typed.actual real) (by simp) arg
  apply simple (caller := (id,old)) (stmt := .check site q) trivial
  rw [wp_check]
  refine ⟨⟨defn,value.symm.trans proved⟩,typed,same,_,ρ,rfl,⟨real.1,?_,real.2.2⟩,fun _ _ => rfl⟩
  intro t m
  rcases List.mem_append.mp m with prior | one
  · exact real.2.1 _ prior
  · cases List.mem_singleton.mp one
    exact proved

theorem models_ret (legal : Static ds id f (.ret site a)) (snap : Snapshot f) :
    Models ds id f (.ret site a) := by
  intro p exit u s old ρ done valid _ typed same real
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at done
  obtain ⟨reply,arg,terms,compiled,rfl,rfl⟩ := done
  have allowed := word_good typed real legal arg
  have range : wf (read s a) := allowed.2.2
  have goals := bundle_holds valid real.1 real.2.1
  have result : ∀ t, some reply = some t →
      some (read s a) = some (t.val ρ) ∧ wf (t.val ρ) := by
    intro t eq
    cases eq
    rw [(argument_value real arg).2]
    exact ⟨rfl,range⟩
  have clausesOk := (expr_list (typed.actual real) result compiled).mpr goals
  apply simple (caller := (id,old)) (stmt := .ret site a) trivial
  rw [wp_ret]
  exact ⟨allowed,rfl,snap same ⟨range,clausesOk⟩⟩

end Makoto.S1.Bridge.Total
