import DataGoalTerm

/-! The conditions that the generator writes for a value of a type, as in
    `wf` of ukehi/src/render.rs, and the tests of a variant. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

def low (t : IntTy) : Int := if Data.signed t then -2^(Data.bits t - 1) else 0
def high (t : IntTy) : Int := if Data.signed t then 2^(Data.bits t - 1) - 1 else 2^(Data.bits t) - 1

theorem between (t : IntTy) (n : Int) : Data.inRange t n = true ↔ low t ≤ n ∧ n ≤ high t := by
  cases t <;> simp [Data.inRange,low,high,Data.signed,Data.bits] <;> omega

namespace Term
abbrev eq (a b : Term) := bin .eq a b
abbrev ne (a b : Term) := bin .ne a b
abbrev le (a b : Term) := bin .le a b
abbrev lt (a b : Term) := bin .lt a b
abbrev and (a b : Term) := bin .and a b
abbrev imp (a b : Term) := bin .imp a b

/-- `min ≤ a ∧ a ≤ max`. -/
def range (a : Term) (t : IntTy) : Term := and (le (int (Goal.low t)) a) (le a (int (Goal.high t)))

/-- A right-associated disjunction, and a conjunction of the same shape. -/
def anyOf : List Term → Term
  | [] => prop false
  | [a] => a
  | a::as => bin .or a (anyOf as)
def allOf : List Term → Term
  | [] => prop true
  | [a] => a
  | a::as => bin .and a (allOf as)

/-- A conjunction without its trivial parts. -/
def both (ts : List Term) : Term := allOf (ts.filter fun t => !decide (t = prop true))

/-- A guarded quantifier, which is trivial if its body is. -/
def forEach (x : Nat) (ty : Ty) (gs : List Term) (body : Term) : Term :=
  if body = prop true then prop true else all x ty (gs.foldr imp body)

/-- The formula variables of `wf` are even, those of contracts odd. -/
abbrev clear (k : Nat) : Term → Bool := only fun i => i % 2 == 1 || decide (i < 2*k)
end Term

def Fields (d : EnumDef) (k : Nat) : List Ty := (d.payloads[k]?).getD []
def hasPayloads (d : EnumDef) : Bool := d.payloads.any fun ts => !ts.isEmpty

section
variable (p : Program)

/-- The claim that a value of an enum or `Option` holds variant `k`. -/
def variantTest (ty : Ty) (a : Term) (k : Nat) : Option Term :=
  match ty with
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => if k < d.variants.length then
        some (if hasPayloads d then (Term.tag i a).eq (.int k) else a.eq (.node (.Enum i) (.variant k) .nil)) else none
    | _ => none
  | .Option _ => if k = 0 then some ((Term.isSome a).eq .no) else if k = 1 then some ((Term.isSome a).eq .yes) else none
  | _ => none

/-- The condition of a type at a nesting depth of quantifiers. -/
def conds : Nat → Ty → Nat → Term → Option Term
  | 0,_,_,_ => none
  | _+1,.Unit,_,_ | _+1,.Bool,_,_ | _+1,.MathInt,_,_ => some (.prop true)
  | _+1,.Int t,_,a => some (a.range t)
  | n+1,.Box t,k,a => conds n t k a
  | n+1,.Array t m,k,a => do
    let x := Term.var (.bound (2*k))
    let body ← conds n t (k+1) (.get t a x)
    return .both [(Term.len a).eq (.int m),.forEach (2*k) .MathInt [.le (.int 0) x,.lt x (.int m)] body]
  | n+1,.Option t,k,a => do
    let x := Term.var (.bound (2*k))
    let body ← conds n t (k+1) x
    return .forEach (2*k) t [a.eq (.node (.Option t) .some (.cons x .nil))] body
  | n+1,.Struct i,k,a => match p.types[i]? with
    | some (.Struct d) => do return .both (← d.fields.zipIdx.mapM fun x => conds n x.1.ty k (.field i x.2 a))
    | _ => none
  | n+1,.Enum i,k,a => match p.types[i]? with
    | some (.Enum d) => do
      let arms ← (List.range d.variants.length).mapM fun v => do
        let parts ← (Fields d v).zipIdx.mapM fun x => conds n x.1 k (.payload (.Enum i) v x.2 a)
        let test ← variantTest p (.Enum i) a v
        return if Term.both parts = .prop true then .prop true else test.imp (.both parts)
      return .both arms
    | _ => none
  | _+1,_,_,_ => none

/-- The condition of a value of a local. A slice occurs only here, and not
    inside another type. -/
def condition (ty : Ty) (a : Term) : Option Term :=
  match ty with
  | .Slice t => do
    let x := Term.var (.bound 0)
    let body ← conds p 64 t 1 (.get t a x)
    return .both [.le (.int 0) (.len a),.le (.len a) (.int (most p t)),
      .forEach 0 .MathInt [.le (.int 0) x,.lt x (.len a)] body]
  | ty => conds p 64 ty 0 a

/-- The fact about a new value, or none if it is trivial. -/
def wf (ty : Ty) (a : Term) : Option (List Term) :=
  (condition p ty a).map fun t => if t = .prop true then [] else [t]
end

variable {p : Program} {ρ : Valuation} {t : IntTy} {a b x y : Term} {m : Bool} {d : Image} {ty : Ty} {n k : Nat}

theorem Term.sameOnly {P Q : Nat → Bool} {t : Term} (more : ∀ x, P x = true → Q x = true) (names : t.only P = true) :
    t.only Q = true := by
  induction t with
  | var x =>
    cases x with
    | free => rfl
    | bound x => exact more x names
  | int | prop | nil => rfl
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih | all _ _ a ih | any _ _ a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih => exact ih names
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [Term.only,Bool.and_eq_true] at names ⊢
    exact ⟨ia names.1,ib names.2⟩
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic | pick _ _ _ a b c ia ib ic =>
    simp only [Term.only,Bool.and_eq_true] at names ⊢
    exact ⟨⟨ia names.1.1,ib names.1.2⟩,ic names.2⟩

  | splice a b c d ia ib ic id =>
    simp only [Term.only,Bool.and_eq_true] at names ⊢
    exact ⟨⟨⟨ia names.1.1.1,ib names.1.1.2⟩,ic names.1.2⟩,id names.2⟩

theorem Term.deeper {t : Term} (h : t.clear k = true) : t.clear (k+1) = true :=
  sameOnly (fun x ok => by simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok ⊢; omega) h

theorem fresh : (fun i => i % 2 == 1 || decide (i < 2*k) : Nat → Bool) (2*k) = false := by
  simp

theorem rangeHolds : (a.range t).holds p ρ ↔ Data.inRange t (a.val p ρ).num = true := by
  rw [between]; simp [Term.range]

theorem anyHolds {ts : List Term} : (Term.anyOf ts).holds p ρ ↔ ∃ t ∈ ts, t.holds p ρ := by
  induction ts with
  | nil => simp [Term.anyOf]
  | cons a ts ih =>
    cases ts with
    | nil => simp [Term.anyOf]
    | cons b ts => simp only [Term.anyOf,Term.holdsOr,ih,List.mem_cons,exists_eq_or_imp]

theorem allHolds {ts : List Term} : (Term.allOf ts).holds p ρ ↔ ∀ t ∈ ts, t.holds p ρ := by
  induction ts with
  | nil => simp [Term.allOf]
  | cons a ts ih =>
    cases ts with
    | nil => simp [Term.allOf]
    | cons b ts => simp only [Term.allOf,Term.holdsAnd,ih,List.mem_cons,forall_eq_or_imp]

theorem bothHolds {ts : List Term} : (Term.both ts).holds p ρ ↔ ∀ t ∈ ts, t.holds p ρ := by
  simp only [Term.both,allHolds,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,and_imp]
  refine forall_congr' fun t => forall_congr' fun _ => ⟨fun h => ?_,fun h _ => h⟩
  by_cases eq : t = .prop true
  · subst eq; simp
  · exact h eq

theorem chained {gs : List Term} : (gs.foldr .imp b).holds p ρ ↔ ((∀ g ∈ gs, g.holds p ρ) → b.holds p ρ) := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp only [List.foldr_cons,Term.holdsImp,ih,List.mem_cons,forall_eq_or_imp,and_imp]

theorem eachHolds {x : Nat} {gs : List Term} : (Term.forEach x ty gs b).holds p ρ ↔ ∀ d, Fit p false ty d →
    (∀ g ∈ gs, g.holds p (ρ.with (.bound x) d)) → b.holds p (ρ.with (.bound x) d) := by
  unfold Term.forEach
  split
  · rename_i eq; subst eq; simp
  · simp only [Term.holdsAll,chained]

theorem mapsTo {α β : Type} {g : α → Option β} {xs : List α} {ys : List β} (ok : xs.mapM g = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → g x = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ok; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨y,one,ys,rest,rfl⟩ := ok
    obtain ⟨len,all⟩ := ih rest
    refine ⟨by simp [len],fun i a b at' at'' => ?_⟩
    cases i with
    | zero => simp at at' at''; subst at' at''; exact one
    | succ i => exact all i a b (by simpa using at') (by simpa using at'')

/-- The image of a list under an indexed function that may fail. -/
theorem indexed {α : Type} {g : α × Nat → Option Term} {xs : List α} {ts : List Term} (ok : xs.zipIdx.mapM g = some ts)
    {P : Term → Prop} : (∀ t ∈ ts, P t) ↔ ∀ (i : Nat) x t, xs[i]? = some x → g (x,i) = some t → P t := by
  obtain ⟨len,all⟩ := mapsTo ok
  simp only [List.length_zipIdx] at len
  constructor
  · intro h i x t at' eq
    have lt : i < ts.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at').choose
    have := all i (x,i) ts[i] (by simp [List.getElem?_zipIdx,at']) (List.getElem?_eq_getElem lt)
    rw [eq] at this; cases this
    exact h _ (List.getElem_mem lt)
  · intro h t inside
    obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
    have lt : i < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at').choose
    exact h i xs[i] t (List.getElem?_eq_getElem lt)
      (all i (xs[i],i) t (by simp [List.getElem?_zipIdx,List.getElem?_eq_getElem lt]) at')

/-! Typed logical values. -/

theorem Fit.loose (h : Fit p true ty d) : Fit p false ty d := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | int => exact .int (by simp)
  | math => exact .math
  | box _ ih => exact .box ih
  | list _ _ ih => exact .list (by simp) ih
  | slice _ _ ih => exact .slice (by simp) ih
  | none => exact .none
  | some _ ih => exact .some ih
  | record found len _ ih => exact .record found len ih
  | variant found low len _ ih => exact .variant found low len ih

/-- The variant that an enum or `Option` value holds. -/
def Image.index : Image → Option Nat
  | .node (.variant k) _ => some k
  | .node .none _ => some 0
  | .node .some _ => some 1
  | _ => none

theorem variantRight {t : Term} (known : variantTest p ty a k = some t) (good : Fit p m ty (a.val p ρ)) :
    t.holds p ρ ↔ (a.val p ρ).index = some k := by
  unfold variantTest at known
  split at known <;> try contradiction
  · split at known <;> try contradiction
    rename_i d found
    split at known <;> try contradiction
    rename_i low
    cases known
    revert good
    generalize eq : a.val p ρ = e
    intro good
    cases good with
    | @variant _ j d' xs seen low' len all =>
      rw [found] at seen; cases seen
      split
      · simp only [Term.holdsEq,Term.valTag,eq,Image.tag,Term.valInt,Image.index,Option.some.injEq,Image.node.injEq,
          Label.int.injEq,and_true]
        omega
      · rename_i none
        have nil : xs = [] := by
          rw [← List.length_eq_zero_iff,len]
          simp only [hasPayloads,Bool.not_eq_true,List.any_eq_false,Bool.not_eq_eq_eq_not,Bool.not_true,
            Bool.not_eq_false,List.isEmpty_iff] at none
          cases row : d.payloads[j]? with
          | none => rfl
          | some ts => simp [none ts (List.mem_of_getElem? row)]
        subst nil
        simp only [Term.holdsEq,eq,Term.valNode,Term.valNil,Image.childrenNode,Image.index,Option.some.injEq,
          Image.node.injEq,Label.variant.injEq,and_true]
  · revert good
    generalize eq : a.val p ρ = e
    intro good
    split at known
    · rename_i zero
      cases known; subst zero
      cases good <;> simp [Term.valIsSome,eq,Image.index]
    · split at known <;> try contradiction
      rename_i one
      cases known; subst one
      cases good <;> simp [Term.valIsSome,eq,Image.index]

@[simp] theorem Valuation.same {x : Name} {ρ : Valuation} : (ρ.with x d) x = d := if_pos rfl

/-- The condition holds exactly for the values that satisfy the type. -/
theorem condsRight {t : Term} (known : conds p n ty k a = some t) (names : a.clear k = true)
    (good : Fit p false ty (a.val p ρ)) : t.holds p ρ ↔ Fit p true ty (a.val p ρ) := by
  induction n generalizing ty k a t ρ with
  | zero => simp [conds] at known
  | succ n ih =>
    revert good
    generalize eq : a.val p ρ = e
    intro good
    cases good <;> simp only [conds,Option.some.injEq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at known
    case slice => contradiction
    case unit => subst known; simp [Fit.unit]
    case bool => subst known; simp [Fit.bool]
    case math => subst known; simp [Fit.math]
    case int i n _ =>
      subst known
      rw [rangeHolds,eq]
      exact ⟨fun h => .int fun _ => h,fun h => by cases h with | int ok => exact ok rfl⟩
    case box s inner =>
      rw [ih known names (by rw [eq]; exact inner),eq]
      exact ⟨.box,fun h => by cases h with | box h => exact h⟩
    case list s m xs _ all =>
      obtain ⟨body,known,rfl⟩ := known
      have here : ∀ i : Int, (Term.get s a (.var (.bound (2*k)))).val p (ρ.with (.bound (2*k)) (.int i)) =
          nth (default p s) xs i := by
        intro i
        rw [Term.valGet,Term.apartVal names fresh,eq]; simp
      have inner : ∀ i : Nat, (lt : i < xs.length) →
          (body.holds p (ρ.with (.bound (2*k)) (.int i)) ↔ Fit p true s xs[i]) := by
        intro i lt
        have val := here i
        simp only [nth,Int.natCast_nonneg,if_true,Int.toNat_natCast,List.getElem?_eq_getElem lt,Option.getD_some] at val
        have := ih (ρ := ρ.with (.bound (2*k)) (.int i)) known
          (by simp only [Term.only,Term.deeper names,Bool.true_and]; simp)
          (by rw [val]; exact all _ (List.getElem_mem lt))
        rwa [val] at this
      simp only [bothHolds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eachHolds,Term.holdsEq,
        Term.valLen,eq,Image.childrenNode,Term.valInt,Image.node.injEq,Label.int.injEq,and_true,Term.holdsLe,Term.holdsLt,
        Image.numInt,Term.valVar,Valuation.same]
      constructor
      · rintro ⟨len,each⟩
        refine .list (fun _ => by omega) fun x inside => ?_
        obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem inside
        exact (inner i lt).mp (each (.int i) .math ⟨by simp,by simp only [Image.numInt]; omega⟩)
      · intro h
        cases h with
        | list len each =>
          have len := len rfl
          refine ⟨by omega,fun d fit bounds => ?_⟩
          cases fit with
          | @math i =>
            simp only [Image.numInt] at bounds
            obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le bounds.1
            exact (inner j (by omega)).mpr (each _ (List.getElem_mem _))
    case none s =>
      obtain ⟨body,known,rfl⟩ := known
      simp only [eachHolds,List.mem_singleton,forall_eq,Term.holdsEq,Term.apartVal names fresh,eq,Term.valNode]
      simp [Fit.none]
    case some s e inner =>
      obtain ⟨body,known,rfl⟩ := known
      have val : (Term.var (.bound (2*k))).val p (ρ.with (.bound (2*k)) e) = e := by simp
      have := ih (ρ := ρ.with (.bound (2*k)) e) known (by simp [Term.only]) (by rw [val]; exact inner)
      rw [val] at this
      simp only [eachHolds,List.mem_singleton,forall_eq,Term.holdsEq,Term.apartVal names fresh,eq,Term.valNode,
        Term.valCons,Term.valNil,Image.childrenNode,Term.valVar,Valuation.same,Image.node.injEq,true_and,List.cons.injEq,
        and_true]
      constructor
      · intro h; exact .some (this.mp (h e inner rfl))
      · rintro h d _ rfl
        cases h with | some h => exact this.mpr h
    case record i d xs found len all =>
      simp only [found,Option.bind_eq_some_iff,Option.some.injEq] at known
      obtain ⟨ts,known,rfl⟩ := known
      rw [bothHolds,indexed known]
      have each : ∀ (j : Nat) (f : FieldDef) t, d.fields[j]? = some f → conds p n f.ty k (.field i j a) = some t →
          ∃ x, xs[j]? = some x ∧ (t.holds p ρ ↔ Fit p true f.ty x) := by
        intro j f t at' known
        have lt : j < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at').choose
        have here := List.getElem?_eq_getElem lt
        have val : (Term.field i j a).val p ρ = xs[j] := by simp [eq,here]
        have := ih (ρ := ρ) known names (by rw [val]; exact all j _ f here at')
        rw [val] at this
        exact ⟨_,here,this⟩
      constructor
      · intro h
        refine .record found len fun j x f at' at'' => ?_
        have lt : j < ts.length := by
          have := (mapsTo known).1
          rw [List.length_zipIdx] at this
          rw [← this]; exact (List.getElem?_eq_some_iff.mp at'').choose
        have made := (mapsTo known).2 j (f,j) ts[j] (by simp [List.getElem?_zipIdx,at'']) (List.getElem?_eq_getElem lt)
        obtain ⟨x',here,iff⟩ := each j f _ at'' made
        rw [at'] at here; cases here
        exact iff.mp (h j f _ at'' made)
      · intro h j f t at' made
        obtain ⟨x,here,iff⟩ := each j f t at' made
        cases h with
        | record found' _ all' =>
          rw [found] at found'; cases found'
          exact iff.mpr (all' j x f here at')
    case variant i v d xs found low len all =>
      simp only [found,Option.bind_eq_some_iff,Option.some.injEq] at known
      obtain ⟨arms,known,rfl⟩ := known
      obtain ⟨size,known⟩ := mapsTo known
      rw [List.length_range] at size
      have loose : Fit p false (.Enum i) (a.val p ρ) := by rw [eq]; exact .variant found low len all
      have arm : ∀ (w : Nat) t, arms[w]? = some t → ∃ (parts : List Term) (test : Term),
          (Fields d w).zipIdx.mapM (fun x => conds p n x.1 k (.payload (.Enum i) w x.2 a)) = some parts ∧
          (test.holds p ρ ↔ v = w) ∧ t = if Term.both parts = .prop true then .prop true else test.imp (.both parts) := by
        intro w t at'
        have lt : w < d.variants.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp at').choose
        have := known w w t (by simp [lt]) at'
        simp only [Option.bind_eq_some_iff,Option.some.injEq] at this
        obtain ⟨parts,made,test,tested,rfl⟩ := this
        refine ⟨parts,test,made,?_,rfl⟩
        rw [variantRight tested loose,eq]; simp [Image.index]
      have each : ∀ (j : Nat) (s : Ty) t, (Fields d v)[j]? = some s → conds p n s k (.payload (.Enum i) v j a) = some t →
          ∃ x, xs[j]? = some x ∧ (t.holds p ρ ↔ Fit p true s x) := by
        intro j s t at' known
        have lt : j < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at').choose
        have here := List.getElem?_eq_getElem lt
        have val : (Term.payload (.Enum i) v j a).val p ρ = xs[j] := by simp [eq,here,chosen]
        have := ih (ρ := ρ) known names (by rw [val]; exact all j _ s here at')
        rw [val] at this
        exact ⟨_,here,this⟩
      rw [bothHolds]
      constructor
      · intro h
        have lt : v < arms.length := by omega
        obtain ⟨parts,test,made,tested,shown⟩ := arm v arms[v] (List.getElem?_eq_getElem lt)
        have h := h _ (List.getElem_mem lt)
        have h : ∀ t ∈ parts, t.holds p ρ := by
          rw [← bothHolds]
          rw [shown] at h
          split at h
          · rename_i triv; rw [triv]; simp
          · exact h (tested.mpr rfl)
        rw [indexed made] at h
        refine .variant found low len fun j x s at' at'' => ?_
        have lt : j < parts.length := by
          have := (mapsTo made).1
          rw [List.length_zipIdx] at this
          rw [← this]; exact (List.getElem?_eq_some_iff.mp at'').choose
        have one := (mapsTo made).2 j (s,j) parts[j] (by simp [List.getElem?_zipIdx,Fields,at'']) (List.getElem?_eq_getElem lt)
        obtain ⟨x',here,iff⟩ := each j s _ at'' one
        rw [at'] at here; cases here
        exact iff.mp (h j s _ at'' one)
      · intro h t inside
        obtain ⟨w,at'⟩ := List.mem_iff_getElem?.mp inside
        obtain ⟨parts,test,made,tested,rfl⟩ := arm w t at'
        split
        · simp
        · simp only [Term.holdsImp,tested]
          rintro rfl
          rw [bothHolds,indexed made]
          intro j s t at' one
          obtain ⟨x,here,iff⟩ := each j s t at' one
          cases h with
          | variant found' _ _ all' =>
            rw [found] at found'; cases found'
            exact iff.mpr (all' j x s here at')

theorem conditionRight {t : Term} (known : condition p ty a = some t) (names : a.clear 0 = true)
    (good : Fit p false ty (a.val p ρ)) : t.holds p ρ ↔ Fit p true ty (a.val p ρ) := by
  unfold condition at known
  split at known
  · rename_i s
    revert good
    generalize eq : a.val p ρ = e
    intro good
    cases good with
    | @slice _ xs _ all =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
      obtain ⟨body,known,rfl⟩ := known
      have here : ∀ i : Int, (Term.get s a (.var (.bound 0))).val p (ρ.with (.bound 0) (.int i)) =
          nth (default p s) xs i := by
        intro i
        rw [Term.valGet,Term.apartVal names (fresh (k := 0)),eq]; simp
      have inner : ∀ i : Nat, (lt : i < xs.length) →
          (body.holds p (ρ.with (.bound 0) (.int i)) ↔ Fit p true s xs[i]) := by
        intro i lt
        have val := here i
        simp only [nth,Int.natCast_nonneg,if_true,Int.toNat_natCast,List.getElem?_eq_getElem lt,Option.getD_some] at val
        have := condsRight (ρ := ρ.with (.bound 0) (.int i)) known
          (by have := Term.deeper names; simp only [Term.clear,Term.only] at this ⊢; rw [this]; rfl)
          (by rw [val]; exact all _ (List.getElem_mem lt))
        rwa [val] at this
      simp only [bothHolds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eachHolds,
        Term.valLen,Term.apartVal names (fresh (k := 0)),eq,Image.childrenNode,Term.valInt,Term.holdsLe,Term.holdsLt,
        Image.numInt,Term.valVar,Valuation.same]
      constructor
      · rintro ⟨_,len,each⟩
        refine .slice (fun _ => by omega) fun x inside => ?_
        obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem inside
        exact (inner i lt).mp (each (.int i) .math ⟨by simp,by simp only [Image.numInt]; omega⟩)
      · intro h
        cases h with
        | slice len each =>
          have len := len rfl
          refine ⟨by omega,by omega,fun d fit bounds => ?_⟩
          cases fit with
          | @math i =>
            simp only [Image.numInt] at bounds
            obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le bounds.1
            exact (inner j (by omega)).mpr (each _ (List.getElem_mem _))
  · exact condsRight known names good

theorem wfRight {ws : List Term} (known : wf p ty a = some ws) (names : a.clear 0 = true) (good : Fit p false ty (a.val p ρ)) :
    (∀ w ∈ ws, w.holds p ρ) ↔ Fit p true ty (a.val p ρ) := by
  obtain ⟨t,made,rfl⟩ := Option.map_eq_some_iff.mp known
  rw [← conditionRight made names good]
  split
  · rename_i eq; subst eq; simp
  · simp

theorem wfHolds {ws : List Term} (known : wf p ty a = some ws) (names : a.clear 0 = true) (good : Fit p true ty (a.val p ρ)) :
    ∀ w ∈ ws, w.holds p ρ := (wfRight known names good.loose).mpr good

#print axioms variantRight
#print axioms conditionRight
end Makoto.S1.Raw.Full.Goal
