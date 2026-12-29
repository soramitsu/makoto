import DataErasedMatchRun

/-! Soundness on the projected cursor. Every obligation and every
    symbolic fact still comes from the original instruction. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {entry : List (Option Term)}
    {site fuel : Nat} {k : GhostKind} {span : Span}
variable [Meaning] {Q : Store → Value → Prop} {L : Logic p f Q} {ini : Nat → Image}
    {x : Stmt} {xs : Block}

theorem token {placeholder : GhostKind} :
    Steps L entry ini ⟨.Ghost placeholder,site,span⟩
      (statement p f entry fuel ⟨.Ghost k,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next' found n s stack h lands
  obtain ⟨_,τ,eq,now⟩ := learn ok good base.le h
  refine instruct found (fun _ _ _ _ eq => by cases eq) ?_ ?_ ?_
  · intro e bad
    contradiction
  · intro d ran _ _
    cases ran
    exact ⟨.block next'::stack,rfl,fun m le => (lands m le).next τ eq s now⟩
  · intro d v ran someValue _
    cases ran
    contradiction

theorem extend (plain : ∀ c yes no, x.kind ≠ .If c yes no)
    (single : ∀ o as, x.kind ≠ .Switch o as)
    (once : ∀ h c i d b flag, x.kind ≠ .While h c i d b flag)
    (ordinary : Steps L entry ini x (Goal.stmt p f entry x)) :
    Steps L entry ini (slotOf x) (statement p f entry fuel x) := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | exact ordinary | skip
  case If c yes no => exact (plain c yes no rfl).elim
  case Switch o as => exact (single o as rfl).elim
  case While h c i d b flag => exact (once h c i d b flag rfl).elim
  case Ghost k =>
    cases k <;> first | exact ordinary | exact token

theorem sequence (one : Steps L entry ini (slotOf x) (statement p f entry fuel x))
    (rest : Runs L entry ini (xs.map slotOf) (block p f entry fuel xs)) :
    Runs L entry ini ((x::xs).map slotOf) (block p f entry fuel (x::xs)) := by
  intro c vers σ o N ρ0 ℓ ok good base w code n s k h lands
  rw [List.map_cons] at code
  obtain ⟨next',found,code⟩ := viewed code
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,okA,ok⟩ := ok
  cases eq : a.next with
  | none =>
    rw [eq] at ok
    simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact one c vers σ a N ρ0 okA good base w next' found n s k h fun n' le =>
      ⟨fun τ eq' => by rw [eq] at eq'; contradiction,(lands n' le).exits⟩
  | some τ =>
    rw [eq] at ok
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,okB,rfl⟩ := ok
    refine one c vers σ a N ρ0 okA good.left base w next' found n s k h fun n' le =>
      ⟨fun τ' eq' s' h' => ?_,fun x inside => ?_⟩
    · rw [eq] at eq'; cases eq'
      exact rest _ _ _ b N ρ0 okB good.right ⟨by have := base.le; omega,base.past⟩ next' code n' s' k h' fun n'' le' =>
        ⟨(lands n'' (by omega)).next,fun x inside => (lands n'' (by omega)).exits x (List.mem_append_right _ inside)⟩
    · exact (lands n' le).exits x (List.mem_append_left _ inside)

mutual
theorem stepAt (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (x : Stmt) (within : ∀ i ∈ callees x, L.may i) :
    Steps L entry ini (slotOf x) (statement p f entry fuel x) := by
  have ordinary := Goal.each (entry := entry) finite post falls x within
  obtain ⟨kind,site,span⟩ := x
  cases kind
  case If c yes no =>
    have left := every finite post falls yes fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inl m)
    have right := every finite post falls no fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inr m)
    simp only [slotOf,slotsOf_eq]
    exact fork left right
  case Switch o as =>
    simp only [slotOf,statement]
    have each := allArms finite post falls as within
    have ok := switchArms (o := o) (site := site) (span := span) each
    rw [patterns] at ok
    exact ok
  case While head test invs dec body flag =>
    have header := every finite post falls head fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inl m)
    have pass := every finite post falls body fun i m =>
      within i (by simp only [callees,List.mem_append]; exact .inr m)
    simp only [slotOf,slotsOf_eq,statement]
    exact loopStep finite header pass
  all_goals exact extend (by simp) (by simp) (by simp) ordinary
theorem every (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (code : Block) (within : ∀ i ∈ calleesIn code, L.may i) :
    Runs L entry ini (code.map slotOf) (block p f entry fuel code) := by
  cases code with
  | nil => exact nothing
  | cons x xs =>
    exact sequence (stepAt finite post falls x
        fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inl m))
      (every finite post falls xs fun i m => within i (by simp only [calleesIn,List.mem_append]; exact .inr m))
theorem allArms (finite : L.tot = true → f.mayDiverge = false) (post : ∀ t v, Post p f ini t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (as : List SwitchArm) (within : ∀ i ∈ calleesOf as, L.may i) :
    ∀ (i : Nat) arm walk, (slotArms as)[i]? = some arm → (walks p f entry fuel as)[i]? = some walk →
      Runs L entry ini arm.body walk := by
  intro i arm walk hit step
  cases as with
  | nil => simp [slotArms] at hit
  | cons x xs =>
    obtain ⟨pat,body⟩ := x
    cases i with
    | zero =>
      simp only [slotArms,slotsOf_eq,walks,List.getElem?_cons_zero,Option.some.injEq] at hit step
      cases hit
      cases step
      exact every finite post falls body fun j m => within j (by simp only [calleesOf,List.mem_append]; exact .inl m)
    | succ i =>
      exact allArms finite post falls xs (fun j m => within j
        (by simp only [calleesOf,List.mem_append]; exact .inr m)) i arm walk
        (by simpa [slotArms] using hit) (by simpa [walks] using step)
end

#print axioms allArms
#print axioms token
#print axioms every

variable {args : List Value} {gs : List Obligation} {s : Store} {n : Nat}

/-- Every run from admissible arguments, in either logic. -/
theorem runs {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block} (made : goals p f fuel = some gs) (body : f.body = some code)
    (valid : ∀ g ∈ gs, L.tot = true ∨ g.cls ≠ .termination → g.Valid p) (finite : L.tot = true → f.mayDiverge = false)
    (good : Suits p f args) (pre : Requires p f args) (post : ∀ t v, Promises p f args t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs) (within : ∀ i ∈ calleesIn code, L.may i)
    (shape : typed p f s = true) (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    L.Go n [.block (machine.start (code.map slotOf))] s := by
  obtain ⟨all,made',rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at made'
  obtain ⟨_,_,_,⟨_,_⟩,code',body',one,_,σ,begin',⟨_,pre'⟩,supp,o,made,_,ended,_,closed,rfl⟩ := made'
  rw [body] at body'; cases body'
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at ended
  obtain ⟨h,past⟩ := starts' begin' good pre.1 shape first
  have pasts : ∀ ρ, Agree f.params.length (seed p args) ρ → Past p σ.cur (inputs args) ρ := by
    intro ρ same l a at'
    obtain ⟨d,decl,lt,rfl⟩ := starting begin' (l := l) (a := a) (by rw [at']; rfl)
    rw [← past l _ at']
    exact (Term.sameVal (by simp [Term.low,lt]) same).symm
  have sound : Sound p L.tot o.goals := by
    intro g inside kind
    have member : g ∈ one ++ o.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed g member) (valid g ((List.mergeSort_perm _ _).mem_iff.mpr member) kind)
  obtain ⟨facts,same⟩ := supposed (ρ := seed p args) supp h.facts fun c inside t shown => by
    have right := renders c.prop (v := ⟨inputs args,inputs args,.unit,fun _ => .unit⟩)
      ⟨fun l t => past l t,fun l t => past l t,fun t eq => by simp [Sym.env] at eq,fun i t eq => by simp [Sym.env] at eq⟩ shown
    simp only [Right,if_true] at right
    exact right.mpr (pre.2 c inside)
  refine every finite post falls code within _ _ pre' o f.params.length (seed p args) made sound ⟨Nat.le_refl _,pasts⟩ _ (machine.init (code.map slotOf)) n s []
    ⟨_,.refl,h.fine,facts,by rw [same]; exact h.sim,shape,by rw [same]; exact h.long⟩ fun n' _ => ⟨fun τ eq => ?_,fun x inside => ?_⟩
  · rw [ended.1] at eq; contradiction
  · rw [ended.2] at inside; contradiction

#print axioms runs
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
