import DataGoalJoin

/-! Contracts at a state, the cut of a loop and its way out. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {ρ ρ' ρ0 : Valuation} {σ τ top : Sym} {s t : Store} {n m k l : Nat} {ty : Ty}
variable {a : Term} {d : Image} {v : Value} {vers vers' : List Nat} {entry : List (Option Term)} {ini : Nat → Image}
variable {tot : Bool} {gs ds : List Obligation} {cls : Class} {site : Nat} {cs : List Clause} {w : View}

/-- The obligations that a run relies on. Termination matters only when the
    run must end. -/
def Sound (p : Program) (tot : Bool) (gs : List Obligation) : Prop :=
  ∀ g ∈ gs, (tot = true ∨ g.cls ≠ .termination) → Good p g

theorem Sound.left {hs : List Obligation} (h : Sound p tot (gs ++ hs)) : Sound p tot gs :=
  fun g inside => h g (List.mem_append_left _ inside)
theorem Sound.right {hs : List Obligation} (h : Sound p tot (gs ++ hs)) : Sound p tot hs :=
  fun g inside => h g (List.mem_append_right _ inside)

/-- The terms of the entry state denote the given values. -/
def Past (p : Program) (entry : List (Option Term)) (ini : Nat → Image) (ρ : Valuation) : Prop :=
  ∀ (l : Nat) t, entry[l]? = some (some t) → t.val p ρ = ini l

/-- The values of a state, for the meaning of its contracts. -/
noncomputable def Sym.view (p : Program) (σ : Sym) (ρ : Valuation) (ini : Nat → Image) : View :=
  ⟨fun l => ((σ.at l).map (·.val p ρ)).getD .unit,ini,.unit,fun _ => .unit⟩

theorem shows' (past : Past p entry ini ρ) : Shows p ρ (σ.env entry) (σ.view p ρ ini) where
  cur l t at' := by
    have : σ.at l = some t := Option.join_eq_some_iff.mpr at'
    simp [Sym.view,this]
  old := past
  result t eq := by simp [Sym.env] at eq
  bound i t eq := by simp [Sym.env] at eq

theorem established (ok : establish p entry cls site cs σ = some (gs,τ)) (plain : cls ≠ .termination)
    (good : Sound p tot gs) (fine : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) :
    (∀ h ∈ τ.facts, h.holds p ρ) ∧ τ.cur = σ.cur ∧
      ∀ c ∈ cs, ∃ t, render p (σ.env entry) true c.prop = some t ∧ t.holds p ρ := by
  induction cs generalizing σ gs with
  | nil =>
    simp only [establish,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨facts,rfl,by simp⟩
  | cons c cs ih =>
    simp only [establish,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨ds,_,t,shown,⟨hs,τ'⟩,rest,rfl,rfl⟩ := ok
    have here : t.holds p ρ := good (σ.raise site cls t) (List.mem_append_right _ (.head _)) (.inr plain) ρ fine facts
    obtain ⟨all,same,more⟩ := ih rest (fun g inside => good g (List.mem_append_right _ (.tail _ inside)))
      (fun h inside => by
        rcases List.mem_append.mp inside with inside | inside
        · exact facts h inside
        · rw [List.mem_singleton] at inside; subst inside; exact here)
    refine ⟨all,same,fun c' inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨t,shown,here⟩
    · exact more c' inside

theorem supposed {site : Option Nat} (ok : suppose p entry site cs σ = some (gs,τ)) (facts : ∀ h ∈ σ.facts, h.holds p ρ)
    (each : ∀ c ∈ cs, ∀ t, render p (σ.env entry) true c.prop = some t → t.holds p ρ) :
    (∀ h ∈ τ.facts, h.holds p ρ) ∧ τ.cur = σ.cur := by
  induction cs generalizing σ gs with
  | nil =>
    simp only [suppose,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨facts,rfl⟩
  | cons c cs ih =>
    simp only [suppose,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨ds,_,t,shown,⟨hs,τ'⟩,rest,rfl,rfl⟩ := ok
    exact ih (σ := σ.assume t) rest (fun h inside => by
        rcases List.mem_append.mp inside with inside | inside
        · exact facts h inside
        · rw [List.mem_singleton] at inside; subst inside; exact each c (.head _) _ shown)
      (fun c' inside u shown => each c' (.tail _ inside) u shown)

theorem supposeCur {site : Option Nat} (ok : suppose p entry site cs σ = some (gs,τ)) : τ.cur = σ.cur := by
  induction cs generalizing σ gs with
  | nil => simp only [suppose,Option.some.injEq,Prod.mk.injEq] at ok; rw [ok.2]
  | cons c cs ih =>
    simp only [suppose,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,⟨_,_⟩,rest,_,rfl⟩ := ok
    exact ih (σ := σ.assume _) rest

theorem measured {site : Option Nat} {dec : List Spec} {ts : List Term} (ok : measure p entry site σ dec = some (gs,ts))
    (shown : Shows p ρ (σ.env entry) w) : ts.map (·.val p ρ) = dec.map (mean p w) := by
  induction dec generalizing gs ts with
  | nil => simp only [measure,Option.some.injEq,Prod.mk.injEq] at ok; simp [← ok.2]
  | cons e es ih =>
    simp only [measure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨ds,_,t,known,⟨hs,ts⟩,rest,_,rfl⟩ := ok
    have := renders e shown known
    simp only [Right,Bool.false_eq_true,if_false] at this
    simp [this,ih rest]

/-! Measures. -/

/-- The lexicographic order of a measure. The component that decreases was
    not negative before. -/
inductive Less : List Int → List Int → Prop where
  | head {x y : Int} {xs ys : List Int} (low : 0 ≤ y) (lt : x < y) (len : xs.length = ys.length) : Less (x::xs) (y::ys)
  | tail {x : Int} {xs ys : List Int} (rest : Less xs ys) : Less (x::xs) (x::ys)

theorem lessLength {xs ys : List Int} (h : Less xs ys) : xs.length = ys.length := by
  induction h with
  | head _ _ len => simp [len]
  | tail _ ih => simp [ih]

theorem ends' : ∀ (n : Nat) (ys : List Int), ys.length = n → Acc Less ys := by
  intro n
  induction n with
  | zero =>
    intro ys len
    cases List.length_eq_zero_iff.mp len
    exact ⟨_,fun _ h => nomatch h⟩
  | succ n ih =>
    have step : ∀ (m : Nat) (y : Int) (ys : List Int), (y+1).toNat = m → ys.length = n → Acc Less (y::ys) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m outer =>
        intro y ys eq len
        induction ih ys len with
        | intro ys _ inner =>
          refine ⟨_,fun zs less => ?_⟩
          cases less with
          | @head x _ xs _ low lt len' => exact outer (x+1).toNat (by omega) x xs rfl (by omega)
          | tail rest => exact inner _ rest (by have := lessLength rest; omega)
    intro ys len
    cases ys with
    | nil => simp at len
    | cons y ys => exact step _ y ys rfl (by simpa using len)

/-- The numbers of a measure. -/
noncomputable def numbers (p : Program) (ρ : Valuation) (ts : List Term) : List Int := ts.map fun t => (t.val p ρ).num

theorem lowered {new old same : List Term} (len : new.length = old.length)
    (h : (Term.anyOf (descents same new old)).holds p ρ) : Less (numbers p ρ new) (numbers p ρ old) := by
  obtain ⟨t,inside,yes⟩ := anyHolds.mp h
  clear h
  induction new generalizing old same with
  | nil => cases old <;> simp [descents] at inside
  | cons x xs ih =>
    cases old with
    | nil => simp at len
    | cons y ys =>
      simp only [descents,List.mem_cons] at inside
      rcases inside with rfl | inside
      · have all := allHolds.mp yes
        have one := all (.le (.int 0) y) (by simp)
        have two := all (.lt x y) (by simp)
        simp only [Term.holdsLe,Term.holdsLt,Term.valInt,Image.numInt] at one two
        exact .head one two (by simpa [numbers] using len)
      · have keep : ∀ (same new old : List Term), t ∈ descents same new old → ∀ u ∈ same, u.holds p ρ := by
          intro same new
          induction new generalizing same with
          | nil => intro old inside; cases old <;> simp [descents] at inside
          | cons x xs ih =>
            intro old inside u member
            cases old with
            | nil => simp [descents] at inside
            | cons y ys =>
              simp only [descents,List.mem_cons] at inside
              rcases inside with rfl | inside
              · exact allHolds.mp yes u (by simp [member])
              · exact ih _ ys inside u (by simp [member])
        have eq := keep _ _ _ inside (.eq x y) (by simp)
        rw [Term.holdsEq] at eq
        have rest := ih (old := ys) (by simpa using len) inside
        simp only [numbers,List.map_cons,eq]
        exact .tail rest

/-! The top of a loop. -/

/-- What the state at the top needs from a state that reaches it. -/
theorem enters {changed : List Nat} {keeps : Nat → Bool} {invs : List Clause} {cur : List (Option Term)} {xs : List Var}
    {ws : List Term} {σb : Sym} {ρe : Valuation} (sliced : cut f changed keeps σ.cur 0 n vers = some (cur,xs,vers'))
    (known : shapes p xs = some ws) (begun : suppose p entry (some site) invs ⟨σ.binders ++ xs,σ.facts ++ ws ++ lengths σ.cur xs,cur⟩ = some (ds,top))
    (old : σ.low n = true) (before : ∀ h ∈ σ.facts, h.holds p ρe) (agree : Agree n ρe ρ)
    (past : ∀ ρ', Agree n ρe ρ' → Past p entry ini ρ') (h : Holds p f ℓ ρ σb s) (long : Long p f ℓ ρe σ.cur)
    (same : ∀ l t, σ.at l = some t → if changed.contains l then keeps l = true → (σb.at l).isSome = true else σb.at l = some t)
    (invariant : ∀ c ∈ invs, ∃ t, render p (σb.env entry) true c.prop = some t ∧ t.holds p ρ) :
    ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' top s ∧ Shows p ρ' (top.env entry) (σb.view p ρ ini) := by
  let D : Nat → Image := (σb.view p ρ ini).cur
  have there : ∀ l t, σb.at l = some t → t.val p ρ = D l ∧ Held p f ℓ s l (D l) := by
    intro l t at'
    have : D l = t.val p ρ := by simp [D,Sym.view,at']
    rw [this]; exact ⟨rfl,h.sim l t at',fun c ty => h.long l t c ty at'⟩
  obtain ⟨ρ',agree',fine,shapes,vals,which⟩ := cuts (D := D) σ.cur 0 n vers cur xs vers' ρ (Nat.le_refl _) .refl h.fine sliced
    (fun i t at' => by
      have at'' : σ.at i = some t := Option.join_eq_some_iff.mpr at'
      refine ⟨Sym.lowAt old at'',?_⟩
      have := same i t at''
      simp only [Nat.zero_add]
      split <;> rename_i hit
      · rw [if_pos hit] at this
        intro yes
        obtain ⟨u,at'⟩ := Option.isSome_iff_exists.mp (this yes)
        exact (there i u at').2
      · rw [if_neg hit] at this
        exact there i t this)
  have whole := agree.trans agree'
  have env : ∀ τ : Sym, τ.cur = cur → Shows p ρ' (τ.env entry) (σb.view p ρ ini) := fun τ eq => {
    cur := fun l t at' => by
      have at' : cur[l]? = some (some t) := by simpa [Sym.env,eq] using at'
      have := (vals l t at').1
      rwa [Nat.zero_add] at this
    old := past ρ' whole
    result := fun t eq => by simp [Sym.env] at eq
    bound := fun i t eq => by simp [Sym.env] at eq }
  have start := env ⟨σ.binders ++ xs,σ.facts ++ ws ++ lengths σ.cur xs,cur⟩ rfl
  have facts : ∀ g ∈ σ.facts ++ ws ++ lengths σ.cur xs, g.holds p ρ' := fun g inside => by
    rcases List.mem_append.mp inside with inside | inside
    rotate_left
    · refine lengthened (fun x member l k ty a role eq at' => ?_) g inside
      obtain ⟨i,k',c,role',decl,type,hit,kept,val⟩ := which x member
      rw [role] at role'
      simp only [Role.version.injEq] at role'
      obtain ⟨rfl,_⟩ := role'
      have here := same (0+i) a at'
      rw [if_pos hit] at here
      obtain ⟨u,at''⟩ := Option.isSome_iff_exists.mp (here kept)
      rw [val,← (there _ u at'').1,h.long _ u c ty at'' decl (type ▸ eq),
        ← Term.sameVal (Sym.lowAt old at') whole,long _ a c ty at' decl (type ▸ eq)]
    rcases List.mem_append.mp inside with inside | inside
    · exact (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 g inside) whole).mp (before g inside)
    · exact shaped known shapes g inside
  obtain ⟨facts,eq⟩ := supposed begun facts (fun c inside t shown => by
    obtain ⟨u,shown',yes⟩ := invariant c inside
    have one := renders c.prop (shows' (σ := σb) (past ρ agree)) shown'
    have two := renders c.prop start shown
    simp only [Right,if_true] at one two
    exact two.mpr (one.mp yes))
  refine ⟨ρ',agree',⟨fine,facts,?_,h.shape,?_⟩,env top eq⟩
  rotate_left
  · rw [eq]
    intro l t c ty at' decl eq'
    obtain ⟨val,_,size⟩ := vals l t (Option.join_eq_some_iff.mp at')
    rw [Nat.zero_add] at val size
    rw [val]; exact size c ty decl eq'
  intro l t at'
  rw [eq] at at'
  obtain ⟨val,real⟩ := vals l t (Option.join_eq_some_iff.mp at')
  rw [Nat.zero_add] at val real
  rw [val]; exact real.1

/-- The state after a loop describes every way out. -/
theorem leaves {h away : Sym} {breaks : List Sym} {i : Nat} {out : Sym}
    (ok : leaving f n vers site h away breaks = some (τ,k,vers')) (at' : (away::breaks)[i]? = some out)
    (holds : Holds p f ℓ ρ out s) (before : ∀ g ∈ h.facts, g.holds p ρ) : ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ s := by
  unfold leaving at ok
  split at ok
  · rename_i none
    simp only [Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,_,_⟩ := ok
    cases List.isEmpty_iff.mp none
    cases i with
    | zero => simp at at'; subst at'; exact ⟨ρ,.refl,holds⟩
    | succ i => simp at at'
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨_,⟨old,lows⟩,⟨τ',k',vers1⟩,done,rfl,_,_⟩ := ok
    have agree : Agree n ρ (ρ.with (.free n .MathInt) (.int i)) := Agree.refl.fresh (Nat.le_refl _)
    have inside : Arm.mk ((Term.var (.free n .MathInt)).eq (.int i)) h.facts.length out ∈
        ((away::breaks).zipIdx.map fun (σ,k) => Arm.mk ((Term.var (.free n .MathInt)).eq (.int k)) h.facts.length σ) :=
      List.mem_map.mpr ⟨(out,i),by rw [List.mem_zipIdx_iff_getElem?]; exact at',rfl⟩
    obtain ⟨ρ',agree',holds'⟩ := joins done inside
      (holds.move (lows out (List.mem_of_getElem? at')) agree (holds.fine.with .math))
      (fun g member => (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 g member) agree).mp (before g member))
      (by simp)
      (fun b member yes => by
        obtain ⟨⟨σ',j⟩,place,rfl⟩ := List.mem_map.mp member
        rw [List.mem_zipIdx_iff_getElem?] at place
        simp only [Term.holdsEq,Term.valVar,Term.valInt,Valuation.same,Image.node.injEq,Label.int.injEq,and_true] at yes
        have : i = j := by omega
        subst this
        simp only at place
        rw [at'] at place; cases place
        rfl)
    exact ⟨ρ',agree.trans (agree'.less (by omega)),holds'.fine,holds'.facts,holds'.sim,holds'.shape,holds'.long⟩

#print axioms established
#print axioms ends'
#print axioms lowered
#print axioms enters
#print axioms leaves
end Makoto.S1.Raw.Full.Goal
