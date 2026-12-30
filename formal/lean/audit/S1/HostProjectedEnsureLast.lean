import HostProjectedEnsureVersions

/-! All final names have the values and type conditions of the
    corresponding exclusive slots, with the length equations the
    generator appends after introducing these names. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

variable [Goal.Meaning]

theorem last (ok : Goal.contract.anyLast p f qs n σ = some τ)
    (st : State p f args t v) (pre : Goal.Within p f args)
    (pos : args.length ≤ n) (len : σ.binders.length = n)
    (sub : qs ⊆ f.params.zipIdx)
    (ready : Ready p (assign args t v τ) σ)
    (read : Initial p (assign args t v τ) entry args)
    (now : Current p f args t (assign args t v τ) qs σ.cur) :
    Ready p (assign args t v τ) τ ∧
    Current p f args t (assign args t v τ) [] τ.cur ∧
    Edge.Satisfied p (assign args t v τ)
      (Goal.lengths entry (τ.binders.drop σ.binders.length)) := by
  induction qs generalizing n σ with
  | nil =>
    cases ok
    exact ⟨ready,now,by simp [Edge.Satisfied,Goal.lengths]⟩
  | cons x qs ih =>
    obtain ⟨q,i⟩ := x
    have rest : qs ⊆ f.params.zipIdx := fun _ mem => sub (.tail _ mem)
    rw [Goal.contract.anyLast] at ok
    split at ok
    · rename_i exclusive
      have index : f.params[i]? = some q := List.mem_zipIdx_iff_getElem?.mp (sub (.head _))
      have yes : Goal.exclusive f i = true := by simp [Goal.exclusive,index,exclusive]
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨d,decl,ws,shape,new⟩ := ok
      obtain ⟨more,names⟩ := extendsNames new
      have name : assign args t v τ (.free n d.ty) = Goal.image (Goal.slot t i) :=
        named (b := ⟨n,d.ty,.version i 1⟩) pos len names rfl
      have cur := updated (d := d) now yes name
      obtain ⟨nextState,same⟩ := next (cur := σ.cur.set i (some (.var (.free n d.ty))))
        st pre ready read yes decl shape name
      obtain ⟨done,slots,finals⟩ := ih new (by omega) (by simp [len]) rest nextState cur
      refine ⟨done,slots,?_⟩
      rw [names,List.drop_left] at finals
      rw [names,List.append_assoc,List.drop_left]
      exact lengths same finals
    rename_i plain
    refine ih ok pos len rest ready ?_
    intro j term atSlot known
    apply now _ _ atSlot
    intro a mem
    rcases List.mem_cons.mp mem with eq|inside
    · cases eq; exact plain
    exact known _ inside

#print axioms last
end Makoto.S1.HostReserve.Projected.Ensure
