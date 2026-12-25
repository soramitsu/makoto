import DataGoalStep

/-! New versions of locals: after an assignment, at a join and at the cut of
    a loop. Each time the old valuation is extended to the new variables. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {ρ ρ' : Valuation} {σ τ : Sym} {s t : Store} {n k l : Nat} {ty : Ty}
variable {a : Term} {d : Image} {v : Value} {vers vers' : List Nat} {arms : List Arm} {arm : Arm}

theorem versions {law : Term → Term} {c : LocalDecl} (ok : version p f n vers σ l law = some (τ,vers')) (old : σ.low n = true)
    (fine : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) (sim : Sim p f ρ σ.cur s) (decl : f.locals[l]? = some c)
    (fit : Fit p true c.ty d) (seen : Sees d v) (put : s.replace l v = some t)
    (means : ∀ ρ', Agree n ρ ρ' → ρ' (.free n c.ty) = d → (law (.var (.free n c.ty))).holds p ρ') :
    ∃ ρ', Agree n ρ ρ' ∧ ρ' (.free n c.ty) = d ∧ Typed p ρ' ∧ (∀ h ∈ τ.facts, h.holds p ρ') ∧ Sim p f ρ' τ.cur t ∧
      τ.cur = σ.cur.set l (some (.var (.free n c.ty))) := by
  simp only [version,decl,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,rfl,k,_,ws,known,rfl,_⟩ := ok
  have same : Agree n ρ (ρ.with (.free n c.ty) d) := Agree.refl.fresh (Nat.le_refl _)
  have val : (Term.var (.free n c.ty)).val p (ρ.with (.free n c.ty) d) = d := by simp
  refine ⟨_,same,by simp,fine.with fit.loose,fun h inside => ?_,fun j u at' => ?_,rfl⟩
  · simp only [List.mem_append,List.mem_singleton] at inside
    rcases inside with (inside | rfl) | inside
    · exact (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 h inside) same).mp (facts h inside)
    · exact means _ same (by simp)
    · exact wfHolds known rfl (by rw [val]; exact fit) h inside
  · dsimp only at at'
    by_cases eq : j = l
    · subst eq
      rw [List.getElem?_set] at at'
      simp only [if_true] at at'
      split at at' <;> simp only [Option.join_some,Option.join_none,Option.some.injEq,reduceCtorEq] at at'
      subst at'
      exact ⟨c,v,decl,Static.slotEq put,by rw [val]; exact fit,by rw [val]; exact seen⟩
    · rw [List.getElem?_set_ne (Ne.symm eq)] at at'
      obtain ⟨c',w,decl',slot,fit',seen'⟩ := sim j u at'
      have keep := Term.sameVal (p := p) (Sym.lowAt old at') same
      exact ⟨c',w,decl',by rw [Static.slotNe put eq]; exact slot,by rw [← keep]; exact fit',by rw [← keep]; exact seen'⟩

theorem atSet {cur : List (Option Term)} {x y : Term} (at' : ((cur.set l (some x))[l]?).join = some y) : y = x := by
  rw [List.getElem?_set] at at'
  simp only [if_true] at at'
  split at at' <;> simp only [Option.join_some,Option.join_none,Option.some.injEq,reduceCtorEq] at at'
  exact at'.symm

theorem defines {more : Term → List Term} {c : LocalDecl} (ok : define p f n vers σ l a more = some (τ,vers'))
    (old : σ.low n = true) (fine : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) (sim : Sim p f ρ σ.cur s)
    (decl : f.locals[l]? = some c) (fit : Fit p true c.ty (a.val p ρ)) (seen : Sees (a.val p ρ) v)
    (put : s.replace l v = some t) (shape : typed p f t = true)
    (long : Long p f ℓ ρ σ.cur) (size : ∀ ty, c.ty = .Slice ty → (a.val p ρ).children.length = ℓ l)
    (extra : ∀ ρ', Agree n ρ ρ' → ρ' (.free n c.ty) = a.val p ρ → ∀ h ∈ more (.var (.free n c.ty)), h.holds p ρ') :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ t := by
  simp only [define,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,small,⟨τ,vers1⟩,made,x,at',_,_,rfl,_⟩ := ok
  obtain ⟨ρ',same,val,fine,facts,sim,cur⟩ := versions made old fine facts sim decl fit seen put fun ρ' same val => by
    rw [Term.holdsEq,Term.valVar,val]; exact Term.sameVal small same
  have eq : x = .var (.free n c.ty) := atSet (by rw [Sym.at,cur] at at'; exact at')
  subst eq
  refine ⟨ρ',same,fine,fun h inside => ?_,sim,shape,?_⟩
  rotate_left
  · show Long p f ℓ ρ' τ.cur
    rw [cur]
    refine (long.keep (fun _ _ at' => Sym.lowAt old at') same).set fun c' ty decl' eq => ?_
    rw [decl] at decl'; cases decl'
    rw [Term.valVar,val]; exact size ty eq
  rcases List.mem_append.mp inside with inside | inside
  · exact facts h inside
  · exact extra ρ' same val h inside

/-- A complete value that enters a local satisfies its type. -/
theorem entersFit {more : Term → List Term} (ok : define p f n vers σ l a more = some (τ,vers')) (seen : Sees d v)
    (live : v.live = true) (put : s.replace l v = some t) (shape : typed p f t = true)
    (new : ∀ c, f.locals[l]? = some c → stored c.ty = true) : ∃ c, f.locals[l]? = some c ∧ Fit p true c.ty d := by
  simp only [define,version,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,⟨c,decl,_,_,ws,known,_⟩,_⟩ := ok
  exact ⟨c,decl,fitting known (slotHas shape (Static.slotEq put) decl) live seen (noSlice (new c decl))⟩

/-! Joins. -/

theorem merges (inside : arm ∈ arms) (only : ∀ b ∈ arms, b.test.holds p ρ → b = arm)
    (lows : ∀ b ∈ arms, b.test.low n = true ∧ b.sym.low n = true) (sim : Sim p f ρ arm.sym.cur s) :
    ∀ (ls : List Nat) (m : Nat) (vers : List Nat) (cur : List (Option Term)) (xs : List Var) (eqs : List Term)
      (vers' : List Nat) (ρ1 : Valuation), n ≤ m → Agree n ρ ρ1 → Typed p ρ1 →
      merge f arms ls m vers = some (cur,xs,eqs,vers') → ∃ ρ', Agree m ρ1 ρ' ∧ Typed p ρ' ∧
        (∀ e ∈ eqs, e.holds p ρ') ∧ ∀ (i l : Nat) t, ls[i]? = some l → cur[i]? = some (some t) →
          ∃ u, arm.sym.at l = some u ∧ t.val p ρ' = u.val p ρ := by
  intro ls
  induction ls with
  | nil =>
    intro m vers cur xs eqs vers' ρ1 _ _ fine ok
    simp only [merge,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨ρ1,.refl,fine,by simp,by simp⟩
  | cons l ls ih =>
    intro m vers cur xs eqs vers' ρ1 le agree fine ok
    simp only [merge] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨⟨cur,xs,eqs,vers1⟩,rest,rfl,rfl,rfl,rfl⟩ := ok
      obtain ⟨ρ',same,fine,eqs,vals⟩ := ih m vers cur xs eqs _ ρ1 le agree fine rest
      refine ⟨ρ',same,fine,eqs,fun i l t at' at'' => ?_⟩
      cases i with
      | zero => simp at at''
      | succ i => exact vals i l t (by simpa using at') (by simpa using at'')
    · rename_i vs all
      obtain ⟨len,all⟩ := mapsTo all
      obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp inside
      have lt : j < vs.length := len ▸ (List.getElem?_eq_some_iff.mp here).choose
      obtain ⟨w,at''⟩ : ∃ w, vs[j]? = some w := ⟨vs[j],List.getElem?_eq_getElem lt⟩
      have mine := all j _ _ here at''
      split at ok
      · contradiction
      · rename_i v head
        split at ok
        · rename_i equal
          have eq : w = v := by simpa using List.all_eq_true.mp equal w (List.mem_of_getElem? at'')
          subst eq
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨⟨cur,xs,eqs,vers1⟩,rest,rfl,rfl,rfl,rfl⟩ := ok
          obtain ⟨ρ',same,fine,eqs,vals⟩ := ih m vers cur xs eqs _ ρ1 le agree fine rest
          refine ⟨ρ',same,fine,eqs,fun i l t at' at'' => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq] at at' at''
            subst at' at''
            exact ⟨w,mine,(Term.sameVal (Sym.lowAt (lows _ inside).2 mine) (agree.trans (same.less le))).symm⟩
          | succ i => exact vals i l t (by simpa using at') (by simpa using at'')
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨c,decl,k,_,⟨cur,xs,eqs,vers1⟩,rest,rfl,rfl,rfl,rfl⟩ := ok
          obtain ⟨c',_,decl',_,fit,_⟩ := sim l w mine
          rw [decl] at decl'; cases decl'
          have agree2 : Agree n ρ (ρ1.with (.free m c.ty) (w.val p ρ)) := agree.fresh le
          obtain ⟨ρ',same,fine,eqs,vals⟩ := ih (m+1) _ cur xs eqs _ _ (by omega) agree2 (fine.with fit.loose) rest
          have val : ρ' (.free m c.ty) = w.val p ρ := by rw [← same.1 m c.ty (by omega)]; simp
          have whole : Agree n ρ ρ' := agree2.trans (same.less (by omega))
          have back : Agree m ρ1 ρ' := (Agree.refl.fresh (Nat.le_refl _)).trans (same.less (by omega))
          refine ⟨ρ',back,fine,fun e member => ?_,fun i l t at' at'' => ?_⟩
          · rcases List.mem_append.mp member with member | member
            · obtain ⟨⟨b,u⟩,both,rfl⟩ := List.mem_map.mp member
              obtain ⟨i,ib⟩ := List.mem_iff_getElem?.mp both
              rw [List.getElem?_zip_eq_some] at ib
              simp only [Term.holdsImp,Term.holdsEq,Term.valVar]
              intro yes
              have mem := List.mem_of_getElem? ib.1
              have eq := only b mem ((Term.sameHolds (lows b mem).1 whole).mpr yes)
              subst eq
              have theirs := all i _ _ ib.1 ib.2
              rw [mine] at theirs; cases theirs
              rw [val]; exact Term.sameVal (Sym.lowAt (lows _ inside).2 mine) whole
            · exact eqs e member
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero,Option.some.injEq] at at' at''
              subst at' at''
              exact ⟨w,mine,val⟩
            | succ i => exact vals i l t (by simpa using at') (by simpa using at'')

theorem mergedLength {ls : List Nat} {cur : List (Option Term)} {xs : List Var} {eqs : List Term}
    (ok : merge f arms ls n vers = some (cur,xs,eqs,vers')) : cur.length = ls.length := by
  induction ls generalizing n vers cur xs eqs vers' with
  | nil => simp only [merge,Option.some.injEq,Prod.mk.injEq] at ok; rw [← ok.1]; rfl
  | cons l ls ih =>
    simp only [merge] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨⟨_,_,_,_⟩,rest,rfl,_⟩ := ok
      simp [ih rest]
    · split at ok <;> try contradiction
      split at ok
      all_goals
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      · obtain ⟨⟨_,_,_,_⟩,rest,rfl,_⟩ := ok
        simp [ih rest]
      · obtain ⟨_,_,_,_,⟨_,_,_,_⟩,rest,rfl,_⟩ := ok
        simp [ih rest]

/-- The state after a join describes the store of the arm that ran. -/
theorem joins (ok : join f n vers σ arms = some (τ,k,vers')) (inside : arm ∈ arms) (h : Holds p f ℓ ρ arm.sym s)
    (before : ∀ h ∈ σ.facts, h.holds p ρ) (yes : arm.test.holds p ρ)
    (only : ∀ b ∈ arms, b.test.holds p ρ → b = arm) : ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ s := by
  simp only [join,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨_,⟨old,lows⟩,⟨cur,xs,eqs,vers1⟩,merged,rfl,_,_⟩ := ok
  obtain ⟨ρ',same,fine,eqs,vals⟩ := merges inside only lows h.sim _ n vers cur xs eqs vers1 ρ (Nat.le_refl _) .refl
    h.fine merged
  have back : ∀ l t, (cur[l]?).join = some t → ∃ u, arm.sym.at l = some u ∧ t.val p ρ' = u.val p ρ := fun l t at' => by
    have at' := Option.join_eq_some_iff.mp at'
    have lt : l < σ.cur.length := by
      have size := mergedLength merged
      simpa [size] using (List.getElem?_eq_some_iff.mp at').choose
    exact vals l l t (by simp [lt]) at'
  refine ⟨ρ',same,fine,fun e member => ?_,fun l t at' => ?_,h.shape,fun l t c ty at' decl eq' => ?_⟩
  · simp only [List.mem_append,List.mem_singleton] at member
    rcases member with ((member | rfl) | member) | member
    · exact (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 e member) same).mp (before e member)
    · exact anyHolds.mpr ⟨_,List.mem_map_of_mem inside,(Term.sameHolds (lows _ inside).1 same).mp yes⟩
    · obtain ⟨b,mem,member⟩ := List.mem_flatMap.mp member
      obtain ⟨g,fact,rfl⟩ := List.mem_map.mp member
      rw [Term.holdsImp]
      intro ran
      have eq := only b mem ((Term.sameHolds (lows b mem).1 same).mpr ran)
      subst eq
      have fact := List.mem_of_mem_drop fact
      exact (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (lows _ mem).2).1 g fact) same).mp
        (h.facts g fact)
    · exact eqs e member
  · obtain ⟨u,mine,eq⟩ := back l t at'
    rw [eq]
    exact h.sim l u mine
  · obtain ⟨u,mine,eq⟩ := back l t at'
    rw [eq]
    exact h.long l u c ty mine decl eq'

/-! The cut of a loop. -/

/-- The slot of a local holds this logical value. A slice has its length. -/
def Held (p : Program) (f : Func) (ℓ : Nat → Nat) (s : Store) (l : Nat) (d : Image) : Prop :=
  Real p f s l d ∧ ∀ c ty, f.locals[l]? = some c → c.ty = .Slice ty → d.children.length = ℓ l

theorem cuts {changed : List Nat} {keeps : Nat → Bool} {D : Nat → Image} :
    ∀ (cs : List (Option Term)) (l m : Nat) (vers : List Nat) (cur : List (Option Term)) (xs : List Var)
      (vers' : List Nat) (ρ1 : Valuation), n ≤ m → Agree n ρ ρ1 → Typed p ρ1 →
      cut f changed keeps cs l m vers = some (cur,xs,vers') →
      (∀ (i : Nat) t, cs[i]? = some (some t) → t.low n = true ∧
        (if changed.contains (l+i) then keeps (l+i) = true → Held p f ℓ s (l+i) (D (l+i))
          else t.val p ρ = D (l+i) ∧ Held p f ℓ s (l+i) (D (l+i)))) →
      ∃ ρ', Agree m ρ1 ρ' ∧ Typed p ρ' ∧ (∀ x ∈ xs, Fit p true x.ty (ρ' x.name)) ∧
        (∀ (i : Nat) t, cur[i]? = some (some t) → t.val p ρ' = D (l+i) ∧ Held p f ℓ s (l+i) (D (l+i))) ∧
        ∀ x ∈ xs, ∃ i k c, x.role = .version (l+i) k ∧ f.locals[l+i]? = some c ∧ x.ty = c.ty ∧
          changed.contains (l+i) = true ∧ keeps (l+i) = true ∧ ρ' x.name = D (l+i) := by
  intro cs
  induction cs with
  | nil =>
    intro l m vers cur xs vers' ρ1 _ _ fine ok _
    simp only [cut,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨ρ1,.refl,fine,by simp,by simp,by simp⟩
  | cons c cs ih =>
    intro l m vers cur xs vers' ρ1 le agree fine ok real
    have later : ∀ (i : Nat) t, cs[i]? = some (some t) → t.low n = true ∧
        (if changed.contains (l+1+i) then keeps (l+1+i) = true → Held p f ℓ s (l+1+i) (D (l+1+i))
          else t.val p ρ = D (l+1+i) ∧ Held p f ℓ s (l+1+i) (D (l+1+i))) := fun i t at' => by
      have := real (i+1) t (by simpa using at')
      rwa [show l+(i+1) = l+1+i by omega] at this
    simp only [cut] at ok
    split at ok <;> rename_i hit
    · split at ok <;> rename_i kept
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨c',decl,k,_,⟨cur,xs,vers1⟩,rest,rfl,rfl,rfl⟩ := ok
        simp only [Bool.and_eq_true] at kept
        obtain ⟨t,rfl⟩ := Option.isSome_iff_exists.mp kept.1
        have here := (real 0 t (by simp)).2
        simp only [Nat.add_zero,hit,if_true] at here
        have here := here kept.2
        have ⟨⟨c2,v,decl2,slot,fit,seen⟩,_⟩ := here
        rw [decl] at decl2; cases decl2
        obtain ⟨ρ',same,fine,shapes,vals,which⟩ := ih (l+1) (m+1) _ cur xs _ _ (by omega) (agree.fresh (ty := c'.ty) (d := D l) le)
          (fine.with fit.loose) rest later
        have val : ρ' (.free m c'.ty) = D l := by rw [← same.1 m c'.ty (by omega)]; simp
        refine ⟨ρ',(Agree.refl.fresh (Nat.le_refl _)).trans (same.less (by omega)),fine,fun x member => ?_,fun i t at' => ?_,fun x member => ?_⟩
        · rcases List.mem_cons.mp member with rfl | member
          · simp only [val]; exact fit
          · exact shapes x member
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
            subst at'
            exact ⟨val,here⟩
          | succ i =>
            have := vals i t (by simpa using at')
            rwa [show l+1+i = l+(i+1) by omega] at this
        · rcases List.mem_cons.mp member with rfl | member
          · exact ⟨0,k,c',rfl,decl,rfl,hit,kept.2,val⟩
          · obtain ⟨i,k,c,all⟩ := which x member
            rw [show l+1+i = l+(i+1) by omega] at all
            exact ⟨i+1,k,c,all⟩
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨⟨cur,xs,vers1⟩,rest,rfl,rfl,rfl⟩ := ok
        obtain ⟨ρ',same,fine,shapes,vals,which⟩ := ih (l+1) m _ cur xs _ ρ1 le agree fine rest later
        refine ⟨ρ',same,fine,shapes,fun i t at' => ?_,fun x member => by
          obtain ⟨i,k,c,all⟩ := which x member
          rw [show l+1+i = l+(i+1) by omega] at all
          exact ⟨i+1,k,c,all⟩⟩
        cases i with
        | zero => simp at at'
        | succ i =>
          have := vals i t (by simpa using at')
          rwa [show l+1+i = l+(i+1) by omega] at this
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨⟨cur,xs,vers1⟩,rest,rfl,rfl,rfl⟩ := ok
      obtain ⟨ρ',same,fine,shapes,vals,which⟩ := ih (l+1) m _ cur xs _ ρ1 le agree fine rest later
      refine ⟨ρ',same,fine,shapes,fun i t at' => ?_,fun x member => by
        obtain ⟨i,k,c,all⟩ := which x member
        rw [show l+1+i = l+(i+1) by omega] at all
        exact ⟨i+1,k,c,all⟩⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
        subst at'
        obtain ⟨small,here⟩ := real 0 t (by simp)
        simp only [Nat.add_zero,hit,if_false,Bool.false_eq_true] at here
        rw [← Term.sameVal small (agree.trans (same.less le))]
        exact here
      | succ i =>
        have := vals i t (by simpa using at')
        rwa [show l+1+i = l+(i+1) by omega] at this

/-- Which entries the cut leaves. -/
theorem cutKeeps {changed : List Nat} {keeps : Nat → Bool} {cs cur : List (Option Term)} {xs : List Var} {i : Nat}
    {t : Term} (ok : cut f changed keeps cs l n vers = some (cur,xs,vers')) (at' : cs[i]? = some (some t)) :
    if changed.contains (l+i) then keeps (l+i) = true → ∃ u, cur[i]? = some (some u) else cur[i]? = some (some t) := by
  induction cs generalizing l n vers cur xs vers' i with
  | nil => simp at at'
  | cons c cs ih =>
    have later : ∀ {n : Nat} {vers vers' : List Nat} {cur : List (Option Term)} {xs : List Var} {i : Nat},
        cut f changed keeps cs (l+1) n vers = some (cur,xs,vers') → cs[i]? = some (some t) →
        if changed.contains (l+(i+1)) then keeps (l+(i+1)) = true → ∃ u, cur[i]? = some (some u)
          else cur[i]? = some (some t) := fun ok at' => by
      have := ih ok at'
      rwa [show ∀ i, l+1+i = l+(i+1) by omega] at this
    simp only [cut] at ok
    split at ok <;> rename_i hit
    · split at ok <;> rename_i kept
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,⟨_,_,_⟩,rest,rfl,_⟩ := ok
        cases i with
        | zero => simp [-List.contains_eq_mem,hit]
        | succ i => simpa using later rest (by simpa using at')
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨⟨_,_,_⟩,rest,rfl,_⟩ := ok
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
          subst at'
          simp only [Option.isSome_some,Bool.true_and] at kept
          simp [-List.contains_eq_mem,hit,kept]
        | succ i => simpa using later rest (by simpa using at')
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨⟨_,_,_⟩,rest,rfl,_⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
        subst at'
        simp [-List.contains_eq_mem,hit]
      | succ i => simpa using later rest (by simpa using at')

theorem shaped {xs : List Var} {ws : List Term} (known : shapes p xs = some ws) (all : ∀ x ∈ xs, Fit p true x.ty (ρ x.name)) :
    ∀ w ∈ ws, w.holds p ρ := by
  induction xs generalizing ws with
  | nil => cases known; simp
  | cons x xs ih =>
    simp only [shapes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
    obtain ⟨one,wfx,rest,more,rfl⟩ := known
    intro w inside
    rcases List.mem_append.mp inside with inside | inside
    · exact wfHolds wfx rfl (all x (.head _)) w inside
    · exact ih more (fun x member => all x (.tail _ member)) w inside

/-- New versions of slices have the lengths of the old ones. -/
theorem lengthened {old : List (Option Term)} {xs : List Var} (all : ∀ x ∈ xs, ∀ l k ty a, x.role = .version l k → x.ty = .Slice ty →
    (old[l]?).join = some a → (ρ x.name).children.length = (a.val p ρ).children.length) :
    ∀ w ∈ lengths old xs, w.holds p ρ := by
  induction xs with
  | nil => simp [lengths]
  | cons x xs ih =>
    intro w inside
    simp only [lengths,List.mem_append] at inside
    rcases inside with inside | inside
    · split at inside
      · rename_i eq role
        simp only [Option.mem_toList,Option.map_eq_some_iff] at inside
        obtain ⟨a,at',rfl⟩ := inside
        rw [Term.holdsEq,Term.valLen,Term.valLen,Term.valVar,all x (.head _) _ _ _ a role eq at']
      · simp at inside
    · exact ih (fun y member => all y (.tail _ member)) w inside

#print axioms defines
#print axioms joins
#print axioms cuts
end Makoto.S1.Raw.Full.Goal
