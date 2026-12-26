import DataGoalGen
import DataGoalRun

/-! What a symbolic state says about a store, and the statements with one
    successor. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f : Func} {ρ σ' : Valuation} {σ τ : Sym} {s t u : Store} {n m l : Nat} {ty : Ty}
variable {a b : Term} {d e : Image} {v w x y : Value} {o : Operand} {cur : List (Option Term)} {it : IntTy}

/-! Scalars seen through a logical value. -/

theorem seesNumber {i : Int} (h : Sees d (number i it)) : d = .int i := by
  cases h with
  | node same len => cases same; cases (List.length_eq_zero_iff.mp len); rfl
theorem seesBit {q : Bool} (h : Sees d (bit q)) : d = .bool q := by
  cases h with
  | node same len => cases same; cases (List.length_eq_zero_iff.mp len); rfl
theorem seesUnit (h : Sees d unit) : d = .unit := by
  cases h with
  | node same len => cases same; cases (List.length_eq_zero_iff.mp len); rfl

theorem scalar {l : Label} {k : Kind} (h : label k = some l) : Sees (.node l []) (.node k []) :=
  .node h rfl (by simp)

theorem liveScalar {k : Kind} (full : k ≠ .hole) : (Value.node k []).live = true := by
  simp [Value.live,Value.every,filled,full]

theorem zeroFit {k : Nat} (ok : zero p k ty = some d) : Fit p false ty d := by
  induction k generalizing ty d with
  | zero => simp [zero] at ok
  | succ k ih =>
    cases ty <;> simp only [zero] at ok
    case Unit => cases ok; exact .unit
    case Bool => cases ok; exact .bool
    case Int => cases ok; exact .int (by simp)
    case MathInt => cases ok; exact .math
    case Array => cases ok; exact .list (by simp) (by simp)
    case Slice => cases ok; exact .slice (by simp) (by simp)
    case Option => cases ok; exact .none
    case Box => exact .box (ih ok)
    case Struct =>
      split at ok <;> try contradiction
      rename_i found
      obtain ⟨xs,all,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len,all⟩ := mapsTo all
      exact .record found len.symm fun i x g at' at'' => ih (all i g x at'' at')
    case Enum =>
      split at ok <;> try contradiction
      rename_i found
      split at ok <;> try contradiction
      obtain ⟨xs,all,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len,all⟩ := mapsTo all
      exact .variant found (by omega) len.symm fun i x g at' at'' => ih (all i g x at'' at')
    all_goals contradiction

/-! Valuations and obligations. -/

/-- Every variable has a value of its carrier, if there is one. -/
def Typed (p : Program) (ρ : Valuation) : Prop := ∀ i ty d, Fit p false ty d → Fit p false ty (ρ (.free i ty))

theorem Typed.with (h : Typed p ρ) (good : Fit p false ty d) : Typed p (ρ.with (.free n ty) d) := by
  intro i t e fit
  unfold Valuation.with
  split
  · rename_i eq; cases eq; exact good
  · exact h i t e fit

def Good (p : Program) (g : Obligation) : Prop :=
  ∀ ρ, Typed p ρ → (∀ h ∈ g.hyps, h.holds p ρ) → g.claim.holds p ρ

theorem Obligation.good {g : Obligation} (whole : g.closed p = true) (valid : g.Valid p) : Good p g := by
  intro ρ fine hyps
  simp only [Obligation.closed,Bool.and_eq_true,List.all_eq_true] at whole
  refine valid ρ (fun x inside => ?_) hyps
  obtain ⟨d,ok⟩ := Option.isSome_iff_exists.mp (whole.2 x inside)
  exact fine _ _ d (zeroFit ok)

/-! States. -/

/-- The slot of a local holds a value with this logical value. -/
def Real (p : Program) (f : Func) (s : Store) (l : Nat) (d : Image) : Prop :=
  ∃ c v, f.locals[l]? = some c ∧ s.locals[l]? = some v ∧ Fit p true c.ty d ∧ Sees d v

def Sim (p : Program) (f : Func) (ρ : Valuation) (cur : List (Option Term)) (s : Store) : Prop :=
  ∀ l t, (cur[l]?).join = some t → Real p f s l (t.val p ρ)

/-- The value of a slice has as many elements as `ℓ` gives. -/
def Long (p : Program) (f : Func) (ℓ : Nat → Nat) (ρ : Valuation) (cur : List (Option Term)) : Prop :=
  ∀ (l : Nat) a c ty, (cur[l]?).join = some a → f.locals[l]? = some c → c.ty = .Slice ty → (a.val p ρ).children.length = ℓ l

theorem Long.less {cur' : List (Option Term)} (h : Long p f ℓ ρ cur)
    (fewer : ∀ (l : Nat) a, (cur'[l]?).join = some a → (cur[l]?).join = some a) : Long p f ℓ ρ cur' :=
  fun l a c ty at' => h l a c ty (fewer l a at')

theorem Long.keep (h : Long p f ℓ ρ cur) (old : ∀ (l : Nat) a, (cur[l]?).join = some a → a.low n = true) (same : Agree n ρ σ') :
    Long p f ℓ σ' cur := fun l a c ty at' decl eq => by
  rw [← Term.sameVal (old l a at') same]; exact h l a c ty at' decl eq

/-- A new value for one local. -/
theorem Long.set {b : Term} (h : Long p f ℓ ρ cur) (new : ∀ c ty, f.locals[l]? = some c → c.ty = .Slice ty →
    (b.val p ρ).children.length = ℓ l) : Long p f ℓ ρ (cur.set l (some b)) := fun j a c ty at' decl eq => by
  by_cases same : j = l
  · subst same
    rw [List.getElem?_set] at at'
    simp only [if_true] at at'
    split at at' <;> simp only [Option.join_some,Option.join_none,Option.some.injEq,reduceCtorEq] at at'
    subst at'
    exact new c ty decl eq
  · rw [List.getElem?_set_ne (Ne.symm same)] at at'
    exact h j a c ty at' decl eq

structure Holds (p : Program) (f : Func) (ℓ : Nat → Nat) (ρ : Valuation) (σ : Sym) (s : Store) : Prop where
  fine : Typed p ρ
  facts : ∀ h ∈ σ.facts, h.holds p ρ
  sim : Sim p f ρ σ.cur s
  shape : typed p f s = true
  long : Long p f ℓ ρ σ.cur

/-- Some valuation that agrees with `ρ` on the first `n` variables. -/
def Models (p : Program) (f : Func) (ℓ : Nat → Nat) (n : Nat) (ρ : Valuation) (σ : Sym) (s : Store) : Prop :=
  ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' σ s

theorem slotHas {c : LocalDecl} (shape : typed p f s = true) (at' : s.locals[l]? = some v)
    (decl : f.locals[l]? = some c) : Static.Has p true c.ty v := by
  simp only [typed,Bool.and_eq_true] at shape
  exact Static.fitsHas (Static.zipAll.mp shape.2 l v c at' decl)

theorem seesNode {k : Kind} {l : Label} {vs : List Value} (same : label k = some l) (h : Sees d (.node k vs)) :
    ∃ ds, d = .node l ds ∧ ds.length = vs.length ∧
      ∀ (i : Nat) d v, ds[i]? = some d → vs[i]? = some v → Sees d v := by
  cases h with
  | gap => cases same
  | box => cases same
  | node same' len all => rw [same] at same'; cases same'; exact ⟨_,rfl,len,all⟩

theorem seesBox {i : Nat} (h : Sees d (.node (.box i) [v])) : Sees d v := by
  cases h with
  | box h => exact h
  | node same => cases same

/-- A complete value satisfies the conditions of its type. -/
theorem fitted {n k : Nat} {t : Term} (known : conds p n ty k a = some t) (good : Static.Has p false ty v) (seen : Sees d v) :
    Fit p true ty d := by
  induction n generalizing ty k a t v d with
  | zero => simp [conds] at known
  | succ n ih =>
    cases good with
    | gap ok => contradiction
    | unit => rw [seesUnit seen]; exact .unit
    | bit => rw [seesBit seen]; exact .bool
    | number ok => rw [seesNumber seen]; exact .int fun _ => ok
    | box inner => exact .box (ih (by simpa only [conds] using known) inner (seesBox seen))
    | array all =>
      simp only [conds,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
      obtain ⟨_,known,_⟩ := known
      obtain ⟨ds,rfl,len,each⟩ := seesNode rfl seen
      refine .list (fun _ => len) fun x inside => ?_
      obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
      have lt := (List.getElem?_eq_some_iff.mp at').choose
      have here := List.getElem?_eq_getElem (len ▸ lt)
      exact ih known (all _ (List.mem_of_getElem? here)) (each i _ _ at' here)
    | none => obtain ⟨ds,rfl,len,_⟩ := seesNode rfl seen; cases List.length_eq_zero_iff.mp len; exact .none
    | some inner =>
      simp only [conds,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
      obtain ⟨_,known,_⟩ := known
      obtain ⟨ds,rfl,len,each⟩ := seesNode rfl seen
      obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
      exact .some (ih known inner (each 0 _ _ rfl rfl))
    | record found len all =>
      simp only [conds,found,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
      obtain ⟨ts,known,_⟩ := known
      obtain ⟨size,known⟩ := mapsTo known
      rw [List.length_zipIdx] at size
      obtain ⟨ds,rfl,len',each⟩ := seesNode rfl seen
      refine .record found (len'.trans len) fun j x g at' at'' => ?_
      have lt : j < ts.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp at'').choose
      have here := List.getElem?_eq_getElem (len' ▸ (List.getElem?_eq_some_iff.mp at').choose)
      exact ih (known j (g,j) ts[j] (by simp [List.getElem?_zipIdx,at'']) (List.getElem?_eq_getElem lt))
        (all j _ g here at'') (each j _ _ at' here)
    | @variant _ w _ _ found low len all =>
      simp only [conds,found,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
      obtain ⟨arms,known,_⟩ := known
      obtain ⟨size,known⟩ := mapsTo known
      rw [List.length_range] at size
      have := known w w arms[w] (by simp [low]) (List.getElem?_eq_getElem (by omega))
      simp only [Option.bind_eq_some_iff] at this
      obtain ⟨ts,known,_⟩ := this
      obtain ⟨size,known⟩ := mapsTo known
      rw [List.length_zipIdx] at size
      obtain ⟨ds,rfl,len',each⟩ := seesNode rfl seen
      refine .variant found low (len'.trans len) fun j x g at' at'' => ?_
      have lt : j < ts.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp at'').choose
      have here := List.getElem?_eq_getElem (len' ▸ (List.getElem?_eq_some_iff.mp at').choose)
      exact ih (known j (g,j) ts[j] (by simp [List.getElem?_zipIdx,Fields,at'']) (List.getElem?_eq_getElem lt))
        (all j _ g here at'') (each j _ _ at' here)
    | slice | vec | refined => simp [conds] at known

theorem fitting {ws : List Term} (known : wf p ty a = some ws) (good : Static.Has p true ty v) (live : v.live = true)
    (seen : Sees d v) (within : ∀ t, ty = .Slice t → v.children.length ≤ most p t) : Fit p true ty d := by
  obtain ⟨t,known,_⟩ := Option.map_eq_some_iff.mp known
  have good := Static.complete good live
  unfold condition at known
  split at known
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨_,known,_⟩ := known
    cases good with
    | gap ok => contradiction
    | slice _ all =>
      obtain ⟨ds,rfl,len,each⟩ := seesNode rfl seen
      refine .slice (fun _ => by rw [len]; exact within _ rfl) fun x inside => ?_
      obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
      have lt := (List.getElem?_eq_some_iff.mp at').choose
      have here := List.getElem?_eq_getElem (len ▸ lt)
      exact fitted known (all _ (List.mem_of_getElem? here)) (each i _ _ at' here)
  · exact fitted known good seen

/-- The type of a new value of a local is no slice. -/
theorem noSlice (new : stored ty = true) : ∀ t, ty = .Slice t → v.children.length ≤ most p t := by
  rintro t rfl; cases new

theorem Sym.lowAt (old : σ.low n = true) (at' : σ.at l = some a) : a.low n = true := by
  simp only [Sym.low,Bool.and_eq_true,List.all_eq_true] at old
  exact old.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.mp at'))

theorem Holds.move (h : Holds p f ℓ ρ σ s) (old : σ.low n = true) (same : Agree n ρ σ') (fine : Typed p σ') :
    Holds p f ℓ σ' σ s where
  fine := fine
  facts := fun t inside => (Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 t inside) same).mp
    (h.facts t inside)
  sim := fun l t at' => Term.sameVal (Sym.lowAt old at') same ▸ h.sim l t at'
  shape := h.shape
  long := h.long.keep (fun _ _ at' => Sym.lowAt old at') same

/-! Logical values of complete values. -/

theorem shape {l : Label} {k : Kind} {vs : List Value} (same : label k = some l) :
    image (.node k vs) = .node l (vs.map image) := by
  cases k <;> simp only [label,reduceCtorEq,Option.some.injEq] at same <;> subst same <;> simp [image,label]

theorem seesImage (h : Sees e v) (live : v.live = true) : e = image v := by
  induction h with
  | gap => simp [Value.live,Value.every,filled,empty] at live
  | box _ ih =>
    simp only [Value.live,Value.every,List.map_cons,List.map_nil,List.all_cons,List.all_nil,Bool.and_true,id,
      Bool.and_eq_true] at live
    simp only [image]; exact ih live.2
  | @node l k ds vs same len all ih =>
    have each : ∀ v ∈ vs, v.live = true := by
      simp only [Value.live,Value.every,Bool.and_eq_true,List.all_eq_true,List.mem_map,id] at live
      exact fun v inside => live.2 _ ⟨v,inside,rfl⟩
    rw [shape same]
    congr 1
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases at' : ds[i]? with
    | none =>
      have : vs[i]? = none := by rw [List.getElem?_eq_none_iff] at at' ⊢; omega
      simp [this]
    | some e =>
      have lt : i < vs.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at').choose
      have here : vs[i]? = some vs[i] := List.getElem?_eq_getElem lt
      rw [here]
      exact congrArg some (ih i e vs[i] at' here (each _ (List.getElem_mem lt)))

theorem children {l : Label} {k : Kind} {vs : List Value} (same : label k = some l)
    (all : ∀ (i : Nat) (v : Value), vs[i]? = some v → Sees (image v) v) : Sees (image (.node k vs)) (.node k vs) := by
  rw [shape same]
  refine .node same (by simp) fun i d v at' at'' => ?_
  rw [List.getElem?_map,at''] at at'
  cases at'
  exact all i v at''

theorem imageSees (h : Static.Has p false ty v) : Sees (image v) v := by
  induction h with
  | gap ok => contradiction
  | unit | bit | number | none => exact children rfl (by simp)
  | box _ ih => exact .box (by simpa only [image] using ih)
  | array _ ih | slice _ _ ih | vec _ _ ih => exact children rfl fun i v at' => ih v (List.mem_of_getElem? at')
  | some _ ih =>
    refine children rfl fun i v at' => ?_
    cases i <;> simp at at'
    subst at'; exact ih
  | @record i d xs _ len _ ih =>
    refine children rfl fun j v at' => ?_
    have lt := (List.getElem?_eq_some_iff.mp at').choose
    exact ih j v _ at' (List.getElem?_eq_getElem (by omega))
  | @variant i k d xs _ _ len _ ih =>
    refine children rfl fun j v at' => ?_
    have lt := (List.getElem?_eq_some_iff.mp at').choose
    exact ih j v _ at' (List.getElem?_eq_getElem (by omega))
  | refined _ _ ih => exact ih

/-- Complete values of one type without boxes are equal if their logical
    values are. The type has a carrier, so the values contain no vector, whose
    capacity is not part of its logical value. -/
theorem imageOne {m : Bool} (one : Static.Has p false ty x) (two : Static.Has p false ty y) (nx : x.owners = []) (ny : y.owners = [])
    (fit : Fit p m ty (image x)) (eq : image x = image y) : x = y := by
  induction one generalizing y with
  | gap ok => contradiction
  | unit => cases two with | gap ok => contradiction | unit => rfl
  | bit =>
    cases two with
    | gap ok => contradiction
    | bit => rw [shape rfl,shape rfl] at eq; simp at eq; rw [eq]
  | number =>
    cases two with
    | gap ok => contradiction
    | number => rw [shape rfl,shape rfl] at eq; simp at eq; rw [eq]
  | box => simp [Static.ownersNil,Kind.owns] at nx
  | vec | refined => generalize image _ = d at fit; cases fit
  | @slice t xs _ all ih =>
    cases two with
    | gap ok => contradiction
    | @slice _ ys _ all' =>
      rw [shape rfl] at fit
      rw [shape rfl,shape rfl] at eq
      simp only [Image.node.injEq,true_and] at eq
      have len : xs.length = ys.length := by simpa using congrArg List.length eq
      rw [Static.ownersNil] at nx ny
      cases fit with | slice _ good =>
      congr 1
      apply List.ext_getElem len
      intro i one two
      have := congrArg (·[i]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem one,List.getElem?_eq_getElem two,Option.map_some,
        Option.some.injEq] at this
      exact ih _ (List.getElem_mem one) (all' _ (List.getElem_mem two)) (nx.2 _ (List.getElem_mem one))
        (ny.2 _ (List.getElem_mem two)) (good _ (List.mem_map_of_mem (List.getElem_mem one))) this
  | @array t xs all ih =>
    generalize same : Ty.Array t xs.length = ty at two
    cases two <;> try contradiction
    case array ys all' =>
      injection same with same len
      subst same
      rw [shape rfl] at fit
      rw [shape rfl,shape rfl] at eq
      simp only [Image.node.injEq,true_and] at eq
      rw [Static.ownersNil] at nx ny
      cases fit with | list _ good =>
      congr 1
      apply List.ext_getElem len
      intro i one two
      have := congrArg (·[i]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem one,List.getElem?_eq_getElem two,Option.map_some,
        Option.some.injEq] at this
      exact ih _ (List.getElem_mem one) (all' _ (List.getElem_mem two)) (nx.2 _ (List.getElem_mem one))
        (ny.2 _ (List.getElem_mem two)) (good _ (List.mem_map_of_mem (List.getElem_mem one))) this
  | none =>
    cases two with
    | gap ok => contradiction
    | none => rfl
    | some => rw [shape rfl,shape rfl] at eq; simp at eq
  | some _ ih =>
    cases two with
    | gap ok => contradiction
    | none => rw [shape rfl,shape rfl] at eq; simp at eq
    | some inner =>
      rw [shape rfl] at fit
      rw [shape rfl,shape rfl] at eq
      rw [Static.ownersNil] at nx ny
      simp only [List.map_cons,List.map_nil,Image.node.injEq,List.cons.injEq,and_true,true_and] at eq
      cases fit with | some good =>
      rw [ih inner (nx.2 _ (by simp)) (ny.2 _ (by simp)) good eq]
  | @record i d xs found len all ih =>
    cases two with
    | gap ok => contradiction
    | record found' len' all' =>
      rw [found] at found'; cases found'
      rw [shape rfl] at fit
      rw [shape rfl,shape rfl] at eq
      simp only [Image.node.injEq,true_and] at eq
      rw [Static.ownersNil] at nx ny
      cases fit with | record found' _ good =>
      rw [found] at found'; cases found'
      congr 1
      apply List.ext_getElem (by omega)
      intro j one two
      have := congrArg (·[j]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem one,List.getElem?_eq_getElem two,Option.map_some,
        Option.some.injEq] at this
      have there := List.getElem?_eq_getElem (l := d.fields) (i := j) (by omega)
      exact ih j _ _ (List.getElem?_eq_getElem one) there (all' j _ _ (List.getElem?_eq_getElem two) there)
        (nx.2 _ (List.getElem_mem one)) (ny.2 _ (List.getElem_mem two))
        (good j _ _ (by rw [List.getElem?_map,List.getElem?_eq_getElem one]; rfl) there) this
  | @variant i k d xs found low len all ih =>
    cases two with
    | gap ok => contradiction
    | variant found' low' len' all' =>
      rw [found] at found'; cases found'
      rw [shape rfl] at fit
      rw [shape rfl,shape rfl] at eq
      simp only [Image.node.injEq,Label.variant.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      rw [Static.ownersNil] at nx ny
      cases fit with | variant found' _ _ good =>
      rw [found] at found'; cases found'
      congr 1
      apply List.ext_getElem (by omega)
      intro j one two
      have := congrArg (·[j]?) eq
      simp only [List.getElem?_map,List.getElem?_eq_getElem one,List.getElem?_eq_getElem two,Option.map_some,
        Option.some.injEq] at this
      have there := List.getElem?_eq_getElem (l := (d.payloads[k]?).getD []) (i := j) (by omega)
      exact ih j _ _ (List.getElem?_eq_getElem one) there (all' j _ _ (List.getElem?_eq_getElem two) there)
        (nx.2 _ (List.getElem_mem one)) (ny.2 _ (List.getElem_mem two))
        (good j _ _ (by rw [List.getElem?_map,List.getElem?_eq_getElem one]; rfl) there) this

theorem ranged {h : Bool} {j : Int} (good : Static.Has p h ty v) (eq : v = number j it) : Data.inRange it j = true := by
  induction good with
  | number ok => cases eq; exact ok
  | refined _ _ ih => exact ih eq
  | _ => cases eq

/-! Operands. -/

theorem loadSlot (ok : load s ⟨l,[]⟩ = some v) : s.locals[l]? = some v ∧ v.live = true := by
  simp only [load,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨r,path,x⟩,⟨root,at',path',go,x',seen,eq⟩,_,live,rfl⟩ := ok
  cases eq
  simp only [resolve,Option.some.injEq] at go
  subst go
  cases seen
  exact ⟨at',live⟩

theorem assignSlot (ok : assign s ⟨l,[]⟩ v = some t) : v.live = true ∧ s.replace l v = some t := by
  simp only [assign,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨⟨r,path,x⟩,⟨root,at',path',go,x',seen,eq⟩,_,live,next,write,put⟩ := ok
  cases eq
  simp only [resolve,Option.some.injEq] at go
  subst go
  cases write
  exact ⟨live.1,put⟩

/-- Every slot of `t` that is not empty has the same value in `s`. -/
def Below (t s : Store) : Prop := ∀ (l : Nat) (v : Value), t.locals[l]? = some v → v.kind ≠ .hole → s.locals[l]? = some v

theorem full (live : v.live = true) : v.kind ≠ .hole := by
  cases v with | node k xs => exact (Static.liveNode.mp live).1

theorem Below.refl : Below s s := fun _ _ h _ => h

theorem emptied (put : s.replace l empty = some t) : Below t s := by
  intro k v at' live
  by_cases same : k = l
  · subst same
    rw [Static.slotEq put] at at'; cases at'
    simp [Value.kind] at live
  · rwa [Static.slotNe put same] at at'

theorem emptiedSim (h : Sim p f ρ cur s) (put : s.replace l empty = some t) : Sim p f ρ (cur.set l none) t := by
  intro k a at'
  have ne : k ≠ l := by
    rintro rfl
    rw [List.getElem?_set] at at'
    simp only [if_true] at at'
    split at at' <;> simp at at'
  rw [List.getElem?_set_ne (Ne.symm ne)] at at'
  obtain ⟨c,v,decl,slot,fit,seen⟩ := h k a at'
  exact ⟨c,v,decl,by rw [Static.slotNe put ne]; exact slot,fit,seen⟩

/-- Reading an operand yields the value of its term, also after earlier
    operands have been moved out. -/
theorem readSees (h : Sim p f ρ σ.cur s) (known : operand σ o = some a) (below : Below t s)
    (read : readOperand t o = some (v,u)) : Sees (a.val p ρ) v ∧ v.live = true := by
  cases o with
  | Const c =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,ok,eq⟩ := read
    cases eq
    cases c with
    | Unit => cases known; cases ok; exact ⟨scalar rfl,liveScalar (by simp)⟩
    | Bool q => cases known; cases ok; cases q <;> exact ⟨scalar rfl,liveScalar (by simp)⟩
    | Int i t =>
      simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨i',int,_,range,rfl⟩ := ok
      simp only [operand,literalOf,int,Option.map_some,Option.some.injEq] at known
      subst known
      exact ⟨scalar rfl,liveScalar (by simp)⟩
    | Bytes => contradiction
  | Copy l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.some.injEq] at read
    obtain ⟨x,got,_,_,eq⟩ := read
    cases eq
    obtain ⟨at',live⟩ := loadSlot got
    obtain ⟨_,w,_,slot,_,seen⟩ := h l a known
    rw [below l v at' (full live)] at slot; cases slot
    exact ⟨seen,live⟩
  | Move l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,got,_,_,eq⟩ := read
    cases eq
    obtain ⟨at',live⟩ := loadSlot got
    obtain ⟨_,w,_,slot,_,seen⟩ := h l a known
    rw [below l v at' (full live)] at slot; cases slot
    exact ⟨seen,live⟩

/-- The value of an operand satisfies the type of the operand. -/
theorem readFit (h : Sim p f ρ σ.cur s) (known : operand σ o = some a) (type : tyOf f o = some ty)
    (read : readOperand t o = some (v,u)) : Fit p true ty (a.val p ρ) := by
  cases o with
  | Const c =>
    cases c <;> simp only [tyOf,Option.some.injEq,reduceCtorEq] at type <;> subst type
    · cases known; exact .unit
    · rename_i q; cases known; cases q <;> exact .bool
    · simp only [readOperand,constant,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
        Option.some.injEq] at read
      obtain ⟨_,⟨i',int,_,range,_⟩,_⟩ := read
      simp only [operand,literalOf,int,Option.map_some,Option.some.injEq] at known
      subst known
      exact .int fun _ => range
  | Copy l | Move l =>
    obtain ⟨_,_,decl,_,fit,_⟩ := h l a known
    simp only [tyOf,decl,Option.map_some,Option.some.injEq] at type
    subst type; exact fit

theorem readMoves (h : Sim p f ρ σ.cur t) (read : readOperand t o = some (v,u)) :
    Sim p f ρ (σ.moved [o]).cur u ∧ Below u t := by
  cases o with
  | Const c | Copy l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    first
    | obtain ⟨_,_,eq⟩ := read; cases eq; exact ⟨h,.refl⟩
    | obtain ⟨_,_,_,_,eq⟩ := read; cases eq; exact ⟨h,.refl⟩
  | Move l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨_,_,_,put,eq⟩ := read
    cases eq
    exact ⟨emptiedSim h put,emptied put⟩

theorem movedTwo {o o' : Operand} : σ.moved [o,o'] = (σ.moved [o]).moved [o'] := by cases o <;> rfl

theorem movedLow {os : List Operand} (old : σ.low n = true) : (σ.moved os).low n = true := by
  induction os generalizing σ with
  | nil => exact old
  | cons o os ih =>
    cases o with
    | Const | Copy => exact ih old
    | Move l =>
      refine ih ?_
      simp only [Sym.low,Bool.and_eq_true,List.all_eq_true] at old ⊢
      refine ⟨old.1,fun x inside => ?_⟩
      rcases List.mem_or_eq_of_mem_set inside with h | rfl
      · exact old.2 x h
      · rfl

theorem atUnset {j : Nat} (at' : ((cur.set l none)[j]?).join = some a) : j ≠ l ∧ (cur[j]?).join = some a := by
  have ne : j ≠ l := by
    rintro rfl
    rw [List.getElem?_set] at at'
    simp only [if_true] at at'
    split at at' <;> simp at at'
  rw [List.getElem?_set_ne (Ne.symm ne)] at at'
  exact ⟨ne,at'⟩

theorem movedLess {os : List Operand} (at' : (σ.moved os).at l = some a) : σ.at l = some a := by
  induction os generalizing σ with
  | nil => exact at'
  | cons o os ih =>
    cases o with
    | Move j => exact (atUnset (ih at')).2
    | Copy | Const => exact ih at'

theorem movedLong {os : List Operand} (h : Long p f ℓ ρ σ.cur) : Long p f ℓ ρ (σ.moved os).cur :=
  h.less fun _ _ at' => movedLess at'

theorem movedFacts {os : List Operand} : (σ.moved os).facts = σ.facts := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih => cases o <;> first | exact ih | (simp only [Sym.moved]; exact ih)

/-- The integer that an operand of a known type yields. -/
theorem readNumber {it' : IntTy} {i : Int} (shape : typed p f s = true) (below : Below t s) (known : intOf f o = some it)
    (read : readOperand t o = some (number i it',u)) : it' = it ∧ Data.inRange it i = true := by
  cases o with
  | Const c =>
    cases c <;> simp only [intOf,reduceCtorEq] at known
    cases known
    simp only [readOperand,constant,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.some.injEq] at read
    obtain ⟨_,⟨i',_,_,range,rfl⟩,eq⟩ := read
    cases eq
    exact ⟨rfl,range⟩
  | Copy l | Move l =>
    simp only [intOf] at known
    split at known <;> try contradiction
    rename_i c decl
    split at known <;> try contradiction
    rename_i ty eq
    cases known
    have : t.locals[l]? = some (number i it') := by
      simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
      obtain ⟨_,got,_,_,eq⟩ := read
      cases eq
      exact (loadSlot got).1
    have good := slotHas shape (below l _ this (by simp [number,Value.kind])) decl
    rw [eq] at good
    generalize shown : number i it' = v at good
    cases good with
    | gap => simp [number,empty] at shown
    | number ok => cases shown; exact ⟨rfl,ok⟩

#print axioms readSees
#print axioms readNumber
#print axioms imageOne
#print axioms readFit
#print axioms fitting
end Makoto.S1.Raw.Full.Goal
