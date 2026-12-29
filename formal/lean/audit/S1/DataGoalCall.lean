import DataGoalFlow
import DataCallRun

/-! Calls whose arguments are values, shared loans and exclusive loans. The caller proves the
    precondition of its callee and learns the postcondition for some result and some final
    values of the exclusive loans. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}
variable {p : Program} {f g : Func} {Q : Store → Value → Prop} {L : Logic p f Q} {entry : List (Option Term)} {ini : Nat → Image}
variable {ρ ρ' ρ0 : Valuation} {σ τ : Sym} {s t u r' : Store} {N n c m site i l : Nat} {a : Term} {tot : Bool} {v : Value} {ty : Ty}
variable {gs : List Obligation} {cs : List Clause} {ts more : List Term} {vs : List Value} {os : List Operand} {E : Env} {w : View}
variable {dst : Option Nat} {args : List Arg} {ghosts : List Spec} {span : Span} {r : Option Term} {e : Image} {back : Bool}
variable {ds : List (Ty × Image)} {cur : List (Option Term)} {loans : Calls.Targets} {news : List (Nat × Term)} {ls vers vers' : List Nat}

/-! Several new variables at once. -/

/-- The variables from `n` on get the values `ds`, each at its type. -/
def Valuation.fill (ρ : Valuation) (n : Nat) (ds : List (Ty × Image)) : Valuation
  | .free i ty => if n ≤ i then
      match ds[i-n]? with
      | some (t,d) => if t = ty then d else ρ (.free i ty)
      | none => ρ (.free i ty)
    else ρ (.free i ty)
  | .bound i => ρ (.bound i)

theorem fillAt {j : Nat} (at' : ds[j]? = some (ty,e)) : (Term.var (.free (n+j) ty)).val p (ρ.fill n ds) = e := by
  show ρ.fill n ds (.free (n+j) ty) = e
  simp [Valuation.fill,at']

theorem Agree.fill : Agree n ρ (ρ.fill n ds) :=
  ⟨fun i ty lt => by simp [Valuation.fill,show ¬ n ≤ i by omega],fun _ => rfl⟩

theorem Typed.fill (h : Typed p ρ) (good : ∀ x ∈ ds, Fit p false x.1 x.2) : Typed p (ρ.fill n ds) := by
  intro i ty d fit
  simp only [Valuation.fill]
  split
  · split
    · rename_i t e at'
      split
      · rename_i eq; subst eq; exact good _ (List.mem_of_getElem? at')
      · exact h i ty d fit
    · exact h i ty d fit
  · exact h i ty d fit

/-! Stores with holes. -/

/-- The terms of a state describe the store, whose slots with a term are typed.
    A hole agrees with every term, so lending changes neither. -/
structure Firm (p : Program) (f : Func) (ρ : Valuation) (cur : List (Option Term)) (s : Store) : Prop where
  sim : Sim p f ρ cur s
  held : ∀ (l : Nat) (a : Term) (v : Value) (c : LocalDecl), (cur[l]?).join = some a → s.locals[l]? = some v → f.locals[l]? = some c → Static.Has p true c.ty v

theorem firm (sim : Sim p f ρ cur s) (shape : typed p f s = true) : Firm p f ρ cur s :=
  ⟨sim,fun _ _ _ _ _ at' decl => slotHas shape at' decl⟩

theorem patchStep {k : Kind} {xs : List Value} {is : List Nat} {x y : Value} (write : patch (i::is) (.node k xs) x = some y) :
    ∃ c z, xs[i]? = some c ∧ patch is c x = some z ∧ y = .node k (xs.set i z) := by
  simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at write
  obtain ⟨c,child,z,deeper,rfl⟩ := write
  exact ⟨c,z,child,deeper,rfl⟩

/-- A value keeps its type if the new part has every type that the old one had. -/
theorem swapHas {pi : List Nat} {x y new : Value} (typed : Static.Has p true ty v) (seen : get pi v = some x)
    (part : ∀ t, Static.Has p true t x → Static.Has p true t new) (write : patch pi v new = some y) : Static.Has p true ty y := by
  induction typed generalizing pi y with
  | refined found _ ih => exact .refined found (ih seen write)
  | gap | unit | bit | number | none =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (by constructor <;> assumption)
    | cons i is => obtain ⟨_,_,child,_⟩ := patchStep write; simp at child
  | box _ ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.box ‹_›)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      cases i <;> simp at child
      subst child; exact .box (ih seen deeper)
  | some _ ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.some ‹_›)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      cases i <;> simp at child
      subst child; exact .some (ih seen deeper)
  | @array t xs all ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.array all)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      have := Static.Has.array (p := p) (h := true) (t := t) (xs := xs.set i z) fun x inside => by
        rcases List.mem_or_eq_of_mem_set inside with old | rfl
        · exact all x old
        · exact ih c (List.mem_of_getElem? child) seen deeper
      rwa [List.length_set] at this
  | @slice t xs len all ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.slice len all)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      refine .slice (by simpa using len) fun x inside => ?_
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact all x old
      · exact ih c (List.mem_of_getElem? child) seen deeper
  | @vec t j k xs len all ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.vec len all)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      refine .vec (by simpa using len) fun x inside => ?_
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact all x old
      · exact ih c (List.mem_of_getElem? child) seen deeper
  | @record j d xs found len all ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.record found len all)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      refine .record found (by simpa using len) fun k x g at' there => ?_
      rw [List.getElem?_set] at at'
      split at at'
      · rename_i eq; subst eq
        split at at' <;> simp at at'
        subst at'; exact ih i c g child there seen deeper
      · exact all k x g at' there
  | @variant j k d xs found low len all ih =>
    cases pi with
    | nil => cases seen; cases write; exact part _ (.variant found low len all)
    | cons i is =>
      obtain ⟨c,z,child,deeper,rfl⟩ := patchStep write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at seen
      refine .variant found low (by simpa using len) fun k x g at' there => ?_
      rw [List.getElem?_set] at at'
      split at at'
      · rename_i eq; subst eq
        split at at' <;> simp at at'
        subst at'; exact ih i c g child there seen deeper
      · exact all k x g at' there

/-- A slot may change where the new part agrees with every term and type that
    the old one had. -/
theorem Firm.swap {pi : List Nat} {x y new : Value} (h : Firm p f ρ cur s) (at' : s.locals[l]? = some v) (seen : get pi v = some x)
    (agrees : ∀ e, Sees e x → Sees e new) (fits : ∀ t, Static.Has p true t x → Static.Has p true t new)
    (write : patch pi v new = some y) (put : s.replace l y = some t) : Firm p f ρ cur t := by
  constructor
  · intro j a have'
    obtain ⟨d,x',decl,slot,fit,sees⟩ := h.sim j a have'
    by_cases same : j = l
    · subst same
      rw [at'] at slot; cases slot
      exact ⟨d,y,decl,Static.slotEq put,fit,refit sees seen agrees write⟩
    · exact ⟨d,x',decl,by rw [Static.slotNe put same]; exact slot,fit,sees⟩
  · intro j a x' d have' slot decl
    by_cases same : j = l
    · subst same
      rw [Static.slotEq put] at slot; cases slot
      exact swapHas (h.held j a v d have' at' decl) seen fits write
    · rw [Static.slotNe put same] at slot; exact h.held j a x' d have' slot decl

/-- A slot may get a hole. -/
theorem Firm.hole {pi : List Nat} {x y : Value} (h : Firm p f ρ cur s) (at' : s.locals[l]? = some v) (seen : get pi v = some x)
    (write : patch pi v empty = some y) (put : s.replace l y = some t) : Firm p f ρ cur t :=
  h.swap at' seen (fun _ _ => .gap) (fun _ _ => .gap rfl) write put

/-- An array whose elements are holes has the type of the array. -/
theorem hollowHas {xs : List Value} (typed : Static.Has p true ty (.node .array xs)) :
    Static.Has p true ty (.node .array (List.replicate xs.length empty)) := by
  generalize same : Value.node .array xs = v at typed
  induction typed with
  | refined found _ ih => exact .refined found (ih same)
  | @array t ys all =>
    cases same
    have := Static.Has.array (p := p) (h := true) (t := t) (xs := List.replicate xs.length empty) fun x inside => by
      rw [List.eq_of_mem_replicate inside]; exact .gap rfl
    rwa [List.length_replicate] at this
  | slice len all =>
    cases same
    exact .slice (by simpa using len) fun x inside => by rw [List.eq_of_mem_replicate inside]; exact .gap rfl
  | _ => cases same

theorem Firm.placed {o : Value × List Nat × Value} {q : Place} {out : Ty × Term} (h : Firm p f ρ σ.cur s)
    (known : place p f σ q = some out) (ok : locate s q = some o) :
    Fit p true out.1 (out.2.val p ρ) ∧ Sees (out.2.val p ρ) o.2.2 ∧ Static.Has p true out.1 o.2.2 := by
  obtain ⟨slot,walk⟩ := located ok
  simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
  obtain ⟨c,decl,a,at',known⟩ := known
  obtain ⟨_,_,decl',slot',fit,seen⟩ := h.sim _ a at'
  rw [decl] at decl'; cases decl'
  rw [slot] at slot'; cases slot'
  exact walked h.sim .refl walk known fit seen (h.held _ a _ c at' slot decl)

/-- The row at a place with a term is the whole array that is there. -/
theorem Firm.row {w : Row} {q : Place} {out : Ty × Term} (h : Firm p f ρ σ.cur s) (known : place p f σ q = some out)
    (ok : rowAt s q = some w) : ∃ xs, w = ⟨w.root,w.path,.array,xs,0,xs.length⟩ ∧ locate s q = some (w.root,w.path,.node .array xs) ∧
      Fit p true out.1 (out.2.val p ρ) ∧ Sees (out.2.val p ρ) (.node .array xs) ∧ Static.Has p true out.1 (.node .array xs) := by
  have one : Static.solo q.proj = true := by
    simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨_,_,_,_,known⟩ := known
    exact projectSolo known
  simp only [rowAt,Static.singleCut one,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨root,path,v⟩,found,_,row,rfl⟩ := ok
  obtain ⟨fit,seen,typed⟩ := h.placed known found
  obtain ⟨k,xs⟩ := v
  have kind : k = .array := by
    revert row typed fit
    generalize out.1 = ty; generalize out.2.val p ρ = e
    intro fit row typed
    cases typed <;> first | rfl | (cases row; done) | (cases fit; done)
  subst kind
  exact ⟨xs,rfl,found,fit,seen,typed⟩

theorem Firm.read {o : Operand} (h : Firm p f ρ cur s) (read : readOperand s o = some (v,t)) : Firm p f ρ cur t := by
  cases o with
  | Const c | Copy l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    first
    | obtain ⟨_,_,eq⟩ := read; cases eq; exact h
    | obtain ⟨_,_,_,_,eq⟩ := read; cases eq; exact h
  | Move l =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,got,_,put,eq⟩ := read
    cases eq
    exact h.hole (pi := []) (loadSlot got).1 rfl rfl put

/-! What is lent. -/

/-- The value of a place is also one of the type of the parameter. -/
theorem lent {s : Ty} (ok : lends p ty s = true) (fit : Fit p true ty e) : Fit p true s e := by
  unfold lends at ok
  split at ok <;> simp only [decide_eq_true_eq,reduceCtorEq] at ok
  · obtain ⟨rfl,le⟩ := ok
    cases fit with
    | list len all => exact .slice (fun yes => by rw [len yes]; exact le) all
  · rw [ok]; exact fit

/-- What comes back has the type of the place again if its length is the old one. -/
theorem unlent {s : Ty} {e' : Image} (ok : lends p ty s = true) (fit : Fit p true ty e) (new : Fit p true s e')
    (len : ∀ t, s = .Slice t → e'.children.length = e.children.length) : Fit p true ty e' := by
  unfold lends at ok
  split at ok <;> simp only [decide_eq_true_eq,reduceCtorEq] at ok
  · obtain ⟨rfl,le⟩ := ok
    have len := len _ rfl
    cases fit with
    | list one all =>
      cases new with
      | slice _ all' => exact .list (fun yes => by simpa [Image.children,one yes] using len) all'
  · rw [ok] at new; exact new

/-- Elements are lent exactly to a slice. -/
theorem lentKind {s : Ty} {d : LocalDecl} {k : Nat} (ok : lends p ty s = true) (decl : g.locals[k]? = some d) (type : d.ty = s) :
    (Calls.elems p g k = true ∧ ∃ t, s = .Slice t) ∨ (Calls.elems p g k = false ∧ s = ty) := by
  subst type
  unfold lends at ok
  split at ok <;> simp only [decide_eq_true_eq,reduceCtorEq] at ok
  · rename_i eq; exact .inl ⟨by simp [Calls.elems,decl,eq,Calls.slices],_,eq⟩
  · rename_i no _
    cases slice : d.ty with
    | Slice t => exact .inl ⟨by simp [Calls.elems,decl,slice,Calls.slices],t,rfl⟩
    | Refined i => exact absurd (ok ▸ slice) (no i)
    | _ => exact .inr ⟨by simp [Calls.elems,decl,slice,Calls.slices],by rw [← slice]; exact ok⟩

/-- The constant term has exactly the value lent by the call machine. -/
theorem constantVal (xs : List Nat) :
    (constantTerm xs).val p ρ = image (Constant.value xs) := by
  simp [constantTerm,chainVal,Constant.value,image,number,label,List.map_map,Function.comp_def]

theorem constantLow (xs : List Nat) : (constantTerm xs).low n = true := by
  change (chain (xs.map fun b : Nat => Term.int b)).low n = true
  induction xs with
  | nil => rfl
  | cons b xs ih => exact ih

/-- The value that one parameter gets. The store of the caller keeps its terms. -/
theorem passSees {m : ParamMode} {q : Arg} {k : Nat} {x : Calls.Loans} {y : Calls.Targets} (h : Firm p f ρ σ.cur t)
    (known : passes p f σ g k m q = some a) (given : Calls.pass p (Calls.elems p g k) t k m q = some (v,x,y,u)) :
    Sees (a.val p ρ) v ∧ v.live = true ∧ Firm p f ρ σ.cur u ∧ y = muts k [q] ∧
      (∀ d t, g.locals[k]? = some d → d.ty = .Slice t → v.children.length ≤ most p t ∧
        (a.val p ρ).children.length = v.children.length) ∧
      ∀ r d, (k,r) ∈ muts k [q] → g.locals[k]? = some d → Fit p true d.ty (a.val p ρ) := by
  -- A lent place has one of two forms.
  have loan : ∀ {r : Place} {ty : Ty} {b : Term}, place p f σ r = some (ty,b) →
      (g.locals[k]?).any (fun d => lends p ty d.ty) = true → ∃ d, g.locals[k]? = some d ∧ lends p ty d.ty = true ∧
        ((Full.partly r (Calls.elems p g k) = true ∧ ∃ t, d.ty = .Slice t) ∨
          (Full.partly r (Calls.elems p g k) = false ∧ ∀ t, d.ty ≠ .Slice t)) := by
    intro r ty b known any
    obtain ⟨d,decl,ok⟩ := (Option.any_eq_true ..).mp any
    refine ⟨d,decl,ok,?_⟩
    simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨_,_,_,_,known⟩ := known
    rcases lentKind ok decl rfl with ⟨yes,slice⟩ | ⟨flat,same⟩
    · exact .inl ⟨by simp [Full.partly,yes],slice⟩
    · refine .inr ⟨by simp [Full.partly,flat,Static.singleCut (projectSolo known)],fun t eq => ?_⟩
      simp [Calls.elems,decl,eq,Calls.slices] at flat
  have long : ∀ {xs : List Value} {ty : Ty} {b : Term} {d : LocalDecl}, Fit p true ty (b.val p ρ) → lends p ty d.ty = true →
      Sees (b.val p ρ) (.node .array xs) → ∀ t, d.ty = .Slice t → xs.length ≤ most p t ∧ (b.val p ρ).children.length = xs.length := by
    intro xs ty b d fit ok seen t eq
    have fit := lent ok fit
    obtain ⟨ds,same,len,_⟩ := seesNode (l := .list) rfl seen
    rw [same]
    rw [eq,same] at fit
    cases fit with | slice le _ => exact ⟨by rw [← len]; exact le rfl,by rw [Image.childrenNode,len]⟩
  cases m <;> cases q <;> simp only [passes,reduceCtorEq] at known
  case Value.Value o =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at known
    obtain ⟨_,plain,known⟩ := known
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at given
    obtain ⟨_,_,read,rfl,_,rfl,rfl⟩ := given
    obtain ⟨seen,live⟩ := readSees h.sim known .refl read
    exact ⟨seen,live,h.read read,rfl,fun d t decl eq => by simp [decl,eq,stored] at plain,by simp [muts]⟩
  case Ref.Const i =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at known
    obtain ⟨d,decl,xs,read,_,⟨ty,len⟩,rfl⟩ := known
    simp only [Calls.pass,read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at given
    obtain ⟨_,_,_,rfl,rfl,_,rfl,rfl⟩ := given
    rw [constantVal]
    refine ⟨imageSees (Constant.typed read),Constant.live _,h,rfl,?_,by simp [muts]⟩
    intro d' t decl' eq
    rw [decl] at decl'; cases decl'
    rw [ty] at eq; cases eq
    simpa [Constant.value,image,label,Value.children] using len
  case Ref.Shared r =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at known
    obtain ⟨⟨ty,b⟩,known,_,any,rfl⟩ := known
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at given
    obtain ⟨_,seen,rfl,_,rfl,rfl⟩ := given
    obtain ⟨d,decl,ok,⟨part,_⟩ | ⟨part,no⟩⟩ := loan known any
    · simp only [view,part,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq] at seen
      obtain ⟨w,found,_,live,rfl⟩ := seen
      obtain ⟨xs,eq,_,fit,sees,_⟩ := h.row known found
      have value : w.value = .node .array xs := by rw [eq]; simp [Row.value]
      rw [value] at live ⊢
      exact ⟨sees,live,h,rfl,fun d' t decl' eq => by rw [decl] at decl'; cases decl'; exact long fit ok sees t eq,by simp [muts]⟩
    · simp only [view,part,Bool.false_eq_true,if_false,load,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Static.guarded,Option.pure_def,Option.some.injEq] at seen
      obtain ⟨o,found,_,live,rfl⟩ := seen
      exact ⟨(h.placed known found).2.1,live,h,rfl,fun d' t decl' eq => by
        rw [decl] at decl'; cases decl'; exact absurd eq (no t),by simp [muts]⟩
  case RefMut.Mut r =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at known
    obtain ⟨⟨ty,b⟩,known,_,any,rfl⟩ := known
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at given
    obtain ⟨_,_,took,rfl,_,rfl,rfl⟩ := given
    obtain ⟨d,decl,ok,⟨part,_⟩ | ⟨part,no⟩⟩ := loan known any
    · simp only [take,part,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at took
      obtain ⟨w,found,_,live,z,write,w',put,rfl,rfl⟩ := took
      obtain ⟨xs,eq,found,fit,sees,typed⟩ := h.row known found
      have value : w.value = .node .array xs := by rw [eq]; simp [Row.value]
      rw [value] at live ⊢
      obtain ⟨slot,walk⟩ := located found
      have write : patch w.path w.root (.node .array (List.replicate xs.length empty)) = some z := by
        rw [eq] at write; simpa [Row.fill] using write
      refine ⟨sees,live,h.swap slot (Static.reads walk) (fun e seen => ?_) (fun _ => hollowHas) write put,rfl,
        fun d' t decl' eq => by rw [decl] at decl'; cases decl'; exact long fit ok sees t eq,fun _ d' _ decl' => ?_⟩
      · simpa using holes (ka := .array) (lo := 0) (hi := xs.length) rfl (Nat.zero_le _) (Nat.le_refl _) seen
      · rw [decl] at decl'; cases decl'; exact lent ok fit
    · simp only [take,part,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at took
      obtain ⟨root,path,x,found,_,live,z,write,w,put,rfl,rfl⟩ := took
      obtain ⟨slot,walk⟩ := located found
      refine ⟨(h.placed known found).2.1,live,h.hole slot (Static.reads walk) write put,rfl,
        fun d' t decl' eq => by rw [decl] at decl'; cases decl'; exact absurd eq (no t),fun _ d' _ decl' => ?_⟩
      rw [decl] at decl'; cases decl'
      exact lent ok (h.placed known found).1


  case RefMut.Scratch n =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      scratchOK,decide_eq_true_eq] at known
    obtain ⟨d,decl,_,⟨ty,_,len,_⟩,rfl⟩ := known
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at given
    obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := given
    rw [Term.valFill,Term.valInt]
    refine ⟨.node rfl (by simp) ?_,?_,h,rfl,?_,?_⟩
    · intro i e v ei vi
      rw [List.getElem?_replicate] at ei vi
      split at ei <;> simp_all only [if_pos,if_neg,Option.some.injEq,reduceCtorEq]
      subst ei vi
      exact .node rfl rfl (by simp)
    · simp [Calls.scratchBytes,Static.liveNode,number,List.mem_replicate]
    · intro d' t decl' eq
      rw [decl] at decl'; cases decl'
      rw [ty] at eq; cases eq
      simpa [Calls.scratchBytes,Image.childrenNode,Value.children] using len
    · intro r d' _ decl'
      rw [decl] at decl'; cases decl'
      rw [ty]
      refine .slice (fun _ => by simpa using len) fun x inside => ?_
      rw [List.eq_of_mem_replicate inside]
      exact .int (fun _ => by decide)

theorem mutsCons {q : Arg} {k : Nat} : muts k (q::args) = muts k [q] ++ muts (k+1) args := by cases q <;> rfl

theorem mutsFar {x : Nat × Option Place} {k : Nat} (inside : x ∈ muts k args) : k ≤ x.1 := by
  induction args generalizing k with
  | nil => simp [muts] at inside
  | cons q args ih =>
    cases q <;> simp only [muts,List.mem_cons] at inside
    case Mut | Scratch =>
      rcases inside with rfl | inside
      · exact Nat.le_refl _
      · have := ih inside; omega
    all_goals have := ih inside; omega

theorem mutsNear {x : Nat × Option Place} {q : Arg} {k : Nat} (inside : x ∈ muts k [q]) : x.1 = k := by
  cases q <;> simp [muts] at inside
  all_goals rw [inside]

/-- The terms of the arguments denote the values that the parameters get. -/
theorem lentSees {k : Nat} {qs : List Param} {looks : Calls.Loans} {back : Calls.Targets} (h : Firm p f ρ σ.cur t)
    (known : passed p f σ g k qs args = some ts) (given : Calls.lend p (Calls.elems p g) t k qs args = some (vs,looks,back,u)) :
    ts.length = vs.length ∧ (∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → Sees (a.val p ρ) v) ∧
      (∀ v ∈ vs, v.live = true) ∧ Firm p f ρ σ.cur u ∧ back = muts k args ∧
      (∀ (i : Nat) a v d t, ts[i]? = some a → vs[i]? = some v → g.locals[k+i]? = some d → d.ty = .Slice t →
        v.children.length ≤ most p t ∧ (a.val p ρ).children.length = v.children.length) ∧
      ∀ (i : Nat) q a d, (k+i,q) ∈ muts k args → ts[i]? = some a → g.locals[k+i]? = some d → Fit p true d.ty (a.val p ρ) := by
  induction qs generalizing k args ts vs looks back t with
  | nil =>
    cases args <;> simp only [passed,Option.some.injEq,reduceCtorEq] at known
    simp only [Calls.lend,Option.some.injEq,Prod.mk.injEq] at given
    obtain ⟨rfl,_,rfl,rfl⟩ := given
    subst known
    exact ⟨rfl,by simp,by simp,h,rfl,by simp,by simp⟩
  | cons q qs ih =>
    cases args with
    | nil => simp [passed] at known
    | cons arg args =>
      simp only [passed,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
      obtain ⟨a,one,ts,rest,rfl⟩ := known
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at given
      obtain ⟨v,x,y,w,first,vs,xs,ys,_,more,rfl,_,rfl,rfl⟩ := given
      obtain ⟨sees,live,firm,rfl,short,fit⟩ := passSees h one first
      obtain ⟨len,all,alive,firm,rfl,shorts,fits⟩ := ih firm rest more
      refine ⟨by simp [len],fun i a v at' at'' => ?_,?_,firm,mutsCons.symm,fun i a' v' d t at'' at' decl eq => ?_,fun i q' a' d inside at' decl => ?_⟩
      · cases i with
        | zero => simp at at' at''; subst at' at''; exact sees
        | succ i => exact all i a v (by simpa using at') (by simpa using at'')
      · intro x inside
        rcases List.mem_cons.mp inside with rfl | inside
        · exact live
        · exact alive x inside
      · cases i with
        | zero => simp at at' at''; subst at' at''; exact short d t decl eq
        | succ i => exact shorts i a' v' d t (by simpa using at'') (by simpa using at') (by rwa [show k+1+i = k+(i+1) by omega]) eq
      · rw [mutsCons] at inside
        cases i with
        | zero =>
          simp at at'; subst at'
          rcases List.mem_append.mp inside with here | far
          · exact fit q' d here decl
          · have := mutsFar far; omega
        | succ i =>
          rcases List.mem_append.mp inside with here | far
          · have := mutsNear here; omega
          · exact fits i q' a' d (by rwa [show k+1+i = k+(i+1) by omega]) (by simpa using at')
              (by rwa [show k+1+i = k+(i+1) by omega])

/-- The terms of the arguments have only variables that exist. -/
theorem passedLow {k : Nat} {qs : List Param} (old : σ.low n = true) (known : passed p f σ g k qs args = some ts) :
    ∀ a ∈ ts, a.low n = true := by
  induction qs generalizing k args ts with
  | nil => cases args <;> simp only [passed,Option.some.injEq,reduceCtorEq] at known; subst known; simp
  | cons q qs ih =>
    cases args with
    | nil => simp [passed] at known
    | cons arg args =>
      simp only [passed,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
      obtain ⟨a,one,ts,rest,rfl⟩ := known
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · generalize q.mode = m at one
        cases m <;> cases arg <;> simp only [passes,reduceCtorEq] at one
        case Value.Value =>
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at one
          obtain ⟨_,_,one⟩ := one; exact operandLow old one
        case Ref.Const =>
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at one
          obtain ⟨_,_,_,_,_,_,rfl⟩ := one
          exact constantLow _
        case RefMut.Scratch =>
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at one
          obtain ⟨_,_,_,_,rfl⟩ := one
          rfl
        all_goals
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at one
          obtain ⟨_,known,_,_,rfl⟩ := one
          exact placeLow old known
      · exact ih rest x inside

/-- The loans of a call are those of the exclusive parameters. -/
theorem passedKeys {k : Nat} {qs : List Param} (known : passed p f σ g k qs args = some ts) :
    ts.length = qs.length ∧ (muts k args).map (·.1) = Calls.params .RefMut k qs := by
  induction qs generalizing k args ts with
  | nil => cases args <;> simp only [passed,Option.some.injEq,reduceCtorEq] at known; subst known; exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    cases args with
    | nil => simp [passed] at known
    | cons arg args =>
      simp only [passed,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
      obtain ⟨a,one,ts,rest,rfl⟩ := known
      obtain ⟨len,keys⟩ := ih rest
      refine ⟨by simp [len],?_⟩
      generalize mode : q.mode = m at one
      cases m <;> cases arg <;> simp only [passes,reduceCtorEq] at one <;>
        simp [muts,Calls.params,mode,keys]

/-! The loans come back. -/

/-- One final value enters the place that it was lent from. -/
theorem gives {q : List Proj} {c : LocalDecl} {root new b : Term} (h : Firm p f ρ σ.cur s) (decl : f.locals[l]? = some c)
    (at' : σ.at l = some root) (path : project p σ c.ty root q = some (ty,b)) (made : rebuild p back σ c.ty root q a = some new)
    {s' : Ty} (ok : lends p ty s' = true) (good : Fit p true s' (a.val p ρ))
    (len : ∀ t, s' = .Slice t → (a.val p ρ).children.length = (b.val p ρ).children.length)
    (part : Sees (a.val p ρ) v) (put : give s ⟨l,q⟩ v = some t) :
    Real p f t l (new.val p ρ) ∧ Firm p f ρ (σ.cur.set l none) t ∧ ∀ j, j ≠ l → t.locals[j]? = s.locals[j]? := by
  -- The value at the place is replaced as a whole.
  have whole : ∃ r pi old w, locate s ⟨l,q⟩ = some (r,pi,old) ∧ patch pi r v = some w ∧ s.replace l w = some t := by
    unfold give at put
    split at put
    · simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Prod.exists] at put
      obtain ⟨r,pi,old,found,_,_,w,write,put⟩ := put
      exact ⟨r,pi,old,w,found,write,put⟩
    · rename_i row found
      simp only [rowAt,Static.singleCut (projectSolo path),Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
        Option.pure_def,Option.some.injEq,Prod.exists] at found
      obtain ⟨r,pi,x,found,_,isRow,rfl⟩ := found
      obtain ⟨fit,_,typed⟩ := h.placed (q := ⟨l,q⟩) (out := (ty,b))
        (by simp only [place,decl,at',Option.bind_eq_bind,Option.bind_some]; exact path) found
      have kind : x.kind = .array := by
        cases typed <;> first | rfl | (cases isRow; done) | (cases fit; done)
      simp only [Option.bind_eq_bind] at put
      split at put <;> simp only [Option.bind_eq_some_iff,Static.guarded,reduceCtorEq] at put
      obtain ⟨_,⟨len,_⟩,w,write,put⟩ := put
      refine ⟨r,pi,x,w,found,?_,put⟩
      simpa [Row.fill,kind] using write
  obtain ⟨r,pi,old,w,found,write,put⟩ := whole
  have good := unlent ok (h.placed (q := ⟨l,q⟩) (out := (ty,b))
    (by simp only [place,decl,at',Option.bind_eq_bind,Option.bind_some]; exact path) found).1 good len
  obtain ⟨slot,walk⟩ := located found
  obtain ⟨_,_,decl',slot',fit,seen⟩ := h.sim l root at'
  rw [decl] at decl'; cases decl'
  have slot : s.locals[l]? = some r := slot
  rw [slot] at slot'; cases slot'
  have := rebuilt h.sim .refl walk path fit seen (h.held l root _ c at' slot decl) made good part write
  refine ⟨⟨c,w,decl,Static.slotEq put,this.1,this.2⟩,⟨fun j b known => ?_,fun j b x d known here decl => ?_⟩,fun j ne => Static.slotNe put ne⟩
  · obtain ⟨ne,known⟩ := atUnset known
    obtain ⟨d,x,decl,here,rest⟩ := h.sim j b known
    exact ⟨d,x,decl,by rw [Static.slotNe put ne]; exact here,rest⟩
  · obtain ⟨ne,known⟩ := atUnset known
    rw [Static.slotNe put ne] at here
    exact h.held j b x d known here decl

/-- All of them. A local that has a new value is not written again. -/
theorem restored {views : List Nat} (h : Firm p f ρ σ.cur s) (long : Long p f ℓ ρ σ.cur) (made : writeBacks p f g ts m loans σ = some (news,cur))
    (vals : ∀ (j : Nat) k q d, loans[j]? = some (k,q) → g.locals[k]? = some d →
      Fit p true d.ty ((Term.var (.free (m+j) d.ty)).val p ρ) ∧ Sees ((Term.var (.free (m+j) d.ty)).val p ρ) (slot r' k) ∧
      ∀ a t, ts[k]? = some a → d.ty = .Slice t →
        ((Term.var (.free (m+j) d.ty)).val p ρ).children.length = (a.val p ρ).children.length)
    (put : Calls.restore views (loans.map fun x => (x.2,slot r' x.1)) s = some t) :
    Firm p f ρ cur t ∧ (∀ x ∈ news, Real p f t x.1 (x.2.val p ρ) ∧ ∀ c ty, f.locals[x.1]? = some c → c.ty = .Slice ty →
        (x.2.val p ρ).children.length = ℓ x.1) ∧
      (∀ l a, (cur[l]?).join = some a → σ.at l = some a) ∧ ∀ l, σ.at l = none → t.locals[l]? = s.locals[l]? := by
  induction loans generalizing m σ s news with
  | nil =>
    simp only [writeBacks,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨rfl,rfl⟩ := made
    simp only [List.map_nil,Calls.restore,Option.some.injEq] at put
    subst put
    exact ⟨h,by simp,fun _ _ at' => at',fun _ _ => rfl⟩
  | cons x loans ih =>
    obtain ⟨k,target⟩ := x
    cases target with
    | none =>
      simp only [writeBacks] at made
      simp only [List.map_cons,Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
      obtain ⟨_,_,put⟩ := put
      exact ih h long made (fun j k' q' d' at' decl => by
        have := vals (j+1) k' q' d' (by simpa using at') decl
        rwa [show m+(j+1) = m+1+j by omega] at this) put
    | some place =>
    obtain ⟨l,q⟩ := place
    simp only [writeBacks,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Prod.exists,Bool.and_eq_true,beq_iff_eq] at made
    obtain ⟨c,decl,d,decl',root,at',ty,b,path,_,⟨fine,stays⟩,new,made,xs,cur',more,rfl,rfl⟩ := made
    simp only [List.map_cons,Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
    obtain ⟨_,_,w,one,put⟩ := put
    obtain ⟨good,part,span⟩ := vals 0 k (some ⟨l,q⟩) d rfl decl'
    obtain ⟨real,firm,others⟩ := gives h decl at' path made fine (by simpa using good)
      (fun t eq => span b t stays eq) (by simpa using part) one
    have spans : ∀ c' ty', f.locals[l]? = some c' → c'.ty = .Slice ty' → (new.val p ρ).children.length = ℓ l := by
      intro c' ty' same eq
      rw [decl] at same; cases same
      rw [← long l root c ty' at' decl eq]
      cases q with
      | nil =>
        simp only [project,rebuild,Option.some.injEq,Prod.mk.injEq] at path made
        obtain ⟨rfl,rfl⟩ := path
        subst made
        have : d.ty = .Slice ty' := by rw [eq] at fine; simpa [lends] using fine
        exact span _ ty' stays this
      | cons z q => rw [eq] at made; exact rebuiltLength made
    obtain ⟨firm,reals,less,rest⟩ := ih (σ := {σ with cur := σ.cur.set l none}) firm (long.less fun _ _ known => (atUnset known).2) more (fun j k' q' d' at' decl => by
      have := vals (j+1) k' q' d' (by simpa using at') decl
      rwa [show m+(j+1) = m+1+j by omega] at this) put
    have gone : Sym.at {σ with cur := σ.cur.set l none} l = none := by
      cases eq : Sym.at {σ with cur := σ.cur.set l none} l with
      | none => rfl
      | some a => exact absurd rfl (atUnset eq).1
    refine ⟨firm,fun x inside => ?_,fun j a known => (atUnset (less j a known)).2,fun j free => ?_⟩
    · rcases List.mem_cons.mp inside with rfl | inside
      · obtain ⟨c,x,decl,here,rest'⟩ := real
        exact ⟨⟨c,x,decl,by rw [rest _ gone]; exact here,rest'⟩,spans⟩
      · exact reals x inside
    · have ne : j ≠ l := by rintro rfl; rw [at'] at free; contradiction
      rw [rest j ?_,others j ne]
      cases eq : Sym.at {σ with cur := σ.cur.set l none} j with
      | none => rfl
      | some a => have := (atUnset eq).2; rw [show σ.at j = (σ.cur[j]?).join from rfl,this] at free; contradiction

theorem finalsLength {j : Nat} {xs : List Var} {after : List (Option Term)}
    (made : finalVars p g site ts m j loans cur = some (xs,more,after)) : xs.length = loans.length := by
  induction loans generalizing m j cur xs more with
  | nil => simp only [finalVars,Option.some.injEq,Prod.mk.injEq] at made; rw [← made.1]; rfl
  | cons x loans ih =>
    simp only [finalVars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at made
    obtain ⟨_,_,_,_,_,_,_,_,_,rest,rfl,_,rfl⟩ := made
    simp [ih rest]

/-- Every final value has a condition for its type. -/
theorem finalsShaped {j : Nat} {xs : List Var} {after : List (Option Term)}
    (made : finalVars p g site ts m j loans cur = some (xs,more,after)) :
    ∀ (i : Nat) k q, loans[i]? = some (k,q) → ∃ d, g.locals[k]? = some d ∧ ∃ ws, wf p d.ty (.var (.free (m+i) d.ty)) = some ws := by
  induction loans generalizing m j cur xs more with
  | nil => simp
  | cons x loans ih =>
    simp only [finalVars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at made
    obtain ⟨d,decl,_,_,ws,shapes,_,_,_,rest,_,_,rfl⟩ := made
    intro i k q at'
    cases i with
    | zero => simp at at'; subst at'; exact ⟨d,decl,ws,by simpa using shapes⟩
    | succ i =>
      have := ih rest i k q (by simpa using at')
      rwa [show m+1+i = m+(i+1) by omega] at this

theorem finalsHold {j : Nat} {xs : List Var} {after : List (Option Term)}
    (made : finalVars p g site ts m j loans cur = some (xs,more,after))
    (good : ∀ (i : Nat) k q d, loans[i]? = some (k,q) → g.locals[k]? = some d → Fit p true d.ty ((Term.var (.free (m+i) d.ty)).val p ρ))
    (old : ∀ k q a d, (k,q) ∈ loans → ts[k]? = some a → g.locals[k]? = some d → Fit p true d.ty (a.val p ρ))
    (span : ∀ (i : Nat) k q d a t, loans[i]? = some (k,q) → g.locals[k]? = some d → ts[k]? = some a → d.ty = .Slice t →
      ((Term.var (.free (m+i) d.ty)).val p ρ).children.length = (a.val p ρ).children.length) :
    ∀ h ∈ more, h.holds p ρ := by
  induction loans generalizing m j cur xs more with
  | nil => simp only [finalVars,Option.some.injEq,Prod.mk.injEq] at made; rw [← made.2.1]; simp
  | cons x loans ih =>
    obtain ⟨k,q⟩ := x
    simp only [finalVars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at made
    obtain ⟨d,decl,a,at',ws,shapes,_,hs,_,rest,_,rfl,rfl⟩ := made
    have fit := good 0 k q d rfl decl
    have fit' := old k q a d (.head _) at' decl
    intro h inside
    simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · exact wfHolds shapes rfl (by simpa using fit) h inside
    · unfold stretched at inside
      split at inside
      · rename_i ty n eq
        simp only [List.mem_singleton] at inside
        subst inside
        rw [Term.holdsEq,Term.valLen,Term.valLen]
        rw [eq] at fit fit'
        simp only [Nat.add_zero] at fit
        rw [eq]
        change Fit p true (.Array ty n) (ρ (.free m (.Array ty n))) at fit
        show Image.int _ = Image.int _
        change Image.int ((ρ (.free m (.Array ty n))).children.length) = _
        generalize ρ (.free m (.Array ty n)) = da at fit ⊢
        cases fit with | list one _ =>
        cases e2 : a.val p ρ with | node la ys =>
        rw [e2] at fit'
        cases fit' with | list two _ =>
        simp [Image.children,one rfl,two rfl]
      · rename_i t eq
        simp only [List.mem_singleton] at inside
        subst inside
        rw [Term.holdsEq,Term.valLen,Term.valLen]
        exact congrArg (fun n : Nat => Image.int n) (span 0 k q d a t rfl decl at' eq)
      · simp at inside
    · exact ih rest (fun i k' q' d' at' decl => by
        have := good (i+1) k' q' d' (by simpa using at') decl
        rwa [show m+(i+1) = m+1+i by omega] at this) (fun k' q' a' d' i => old k' q' a' d' (.tail _ i))
        (fun i k' q' d' a' t at' decl here eq => by
          have := span (i+1) k' q' d' a' t (by simpa using at') decl here eq
          rwa [show m+(i+1) = m+1+i by omega] at this) h inside

/-- What the parameters are afterwards. -/
theorem finalsEnv {j : Nat} {xs : List Var} {after : List (Option Term)}
    (made : finalVars p g site ts m j loans cur = some (xs,more,after)) {l : Nat} {a : Term} (at' : after[l]? = some (some a)) :
    (∃ (i : Nat) (q : Option Place) (d : LocalDecl), loans[i]? = some (l,q) ∧ g.locals[l]? = some d ∧ a = .var (.free (m+i) d.ty)) ∨
      ((∀ q, (l,q) ∉ loans) ∧ cur[l]? = some (some a)) := by
  induction loans generalizing m j cur xs more with
  | nil =>
    simp only [finalVars,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,rfl⟩ := made
    exact .inr ⟨by simp,at'⟩
  | cons x loans ih =>
    obtain ⟨k,q⟩ := x
    simp only [finalVars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
      Prod.exists] at made
    obtain ⟨d,decl,_,_,_,_,_,_,_,rest,_,_,rfl⟩ := made
    rcases ih rest with ⟨i,q',d',here,decl',rfl⟩ | ⟨far,here⟩
    · exact .inl ⟨i+1,q',d',by simpa using here,decl',by rw [show m+(i+1) = m+1+i by omega]⟩
    · rw [List.getElem?_set] at here
      split at here
      · rename_i eq; subst eq
        split at here <;> simp only [Option.some.injEq,reduceCtorEq] at here
        exact .inl ⟨0,q,d,rfl,decl,here.symm⟩
      · rename_i ne
        refine .inr ⟨fun q' inside => ?_,here⟩
        rcases List.mem_cons.mp inside with eq | inside
        · cases eq; exact ne rfl
        · exact far q' inside

/-! New versions. -/

theorem lookupOnly {x : Nat × Term} (once : separate (news.map (·.1)) = true) (inside : x ∈ news) : news.lookup x.1 = some x.2 := by
  induction news with
  | nil => simp at inside
  | cons y news ih =>
    simp only [List.map_cons,separate,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at once
    rcases List.mem_cons.mp inside with rfl | inside
    · obtain ⟨k,b⟩ := x; simp [List.lookup]
    · have ne : (x.1 == y.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro eq
        exact once.1 (eq ▸ List.mem_map_of_mem inside)
      rw [List.lookup_cons,ne]
      exact ih once.2 inside

theorem spotOf (inside : l ∈ ls) : ls[ls.idxOf l]? = some l := by
  induction ls with
  | nil => simp at inside
  | cons k ls ih =>
    by_cases eq : k = l
    · simp [List.idxOf_cons,eq]
    · have ne : (k == l) = false := by simpa using eq
      rcases List.mem_cons.mp inside with rfl | inside
      · exact absurd rfl eq
      · simp [List.idxOf_cons,ne,ih inside]

def typeAt (f : Func) (l : Nat) : Ty := ((f.locals[l]?).map (·.ty)).getD .Unit

theorem renamedVal {W : Nat → Image} (known : renamed f n ls l = some a) (inside : l ∈ ls) :
    a.val p (ρ.fill n (ls.map fun l => (typeAt f l,W l))) = W l := by
  obtain ⟨d,decl,rfl⟩ := Option.map_eq_some_iff.mp known
  refine fillAt ?_
  rw [List.getElem?_map,spotOf inside]
  simp [typeAt,decl]

/-! The rule of a call. -/

theorem Firm.less {cur' : List (Option Term)} (h : Firm p f ρ cur s)
    (less : ∀ (l : Nat) (a : Term), (cur'[l]?).join = some a → (cur[l]?).join = some a) : Firm p f ρ cur' s :=
  ⟨fun l a at' => h.sim l a (less l a at'),fun l a v c at' => h.held l a v c (less l a at')⟩

theorem Firm.keep (h : Firm p f ρ cur s) (old : ∀ (l : Nat) (a : Term), (cur[l]?).join = some a → a.low n = true) (agree : Agree n ρ ρ') :
    Firm p f ρ' cur s := by
  refine ⟨fun l a at' => ?_,h.held⟩
  obtain ⟨c,v,decl,slot,fit,seen⟩ := h.sim l a at'
  have keep := Term.sameVal (p := p) (old l a at') agree
  exact ⟨c,v,decl,slot,keep ▸ fit,keep ▸ seen⟩

theorem installedAt (at' : ((installed f n ls cur)[l]?).join = some a) :
    (l ∈ ls ∧ renamed f n ls l = some a) ∨ (l ∉ ls ∧ (cur[l]?).join = some a) := by
  simp only [installed,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,Nat.zero_add] at at'
  cases here : cur[l]? with
  | none => simp [here] at at'
  | some x =>
    simp only [here,Option.map_some,Function.comp_apply,Option.join_some] at at'
    by_cases inside : l ∈ ls
    · simp only [List.contains_eq_mem,inside,decide_true,if_true] at at'; exact .inl ⟨inside,at'⟩
    · simp only [List.contains_eq_mem,inside,decide_false,Bool.false_eq_true,if_false] at at'
      exact .inr ⟨inside,by simpa using at'⟩

/-- The terms of the arguments denote their values in the contract of the callee. -/
theorem showsArgs (len : ts.length = vs.length)
    (same : ∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → a.val p ρ = image v) :
    ∀ (l : Nat) t, (ts.map some)[l]? = some (some t) → t.val p ρ = inputs vs l := by
  intro l t at'
  simp only [List.getElem?_map,Option.map_eq_some_iff,Option.some.injEq,exists_eq_right] at at'
  have lt : l < vs.length := len ▸ (List.getElem?_eq_some_iff.mp at').choose
  have here := List.getElem?_eq_getElem lt
  rw [same l t _ at' here]
  simp [inputs,here]

theorem demanded (ok : demands p E σ site cs = some gs) (good : Sound p tot gs) (h : Holds p f ℓ ρ σ s) (shows' : Shows p ρ E w) :
    ∀ c ∈ cs, (mean p w c.prop).yes := by
  induction cs generalizing gs with
  | nil => simp
  | cons c cs ih =>
    simp only [demands,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,t,shown,hs,rest,rfl⟩ := ok
    intro c' inside
    rcases List.mem_cons.mp inside with rfl | inside
    · have yes := good _ (.head _) (.inr (by simp [Sym.raise])) ρ h.fine h.facts
      have right := renders c'.prop shows' shown
      simp only [Right,if_true] at right
      exact right.mp yes
    · exact ih rest (fun g m => good g (.tail _ m)) c' inside

theorem granted (ok : cs.mapM (fun c => render p E true c.prop) = some more) (shows' : Shows p ρ E w)
    (all : ∀ c ∈ cs, (mean p w c.prop).yes) : ∀ t ∈ more, t.holds p ρ := by
  intro t inside
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨len,each⟩ := mapsTo ok
  have lt : j < cs.length := len ▸ (List.getElem?_eq_some_iff.mp at').choose
  have here := List.getElem?_eq_getElem lt
  have right := renders cs[j].prop shows' (each j _ t here at')
  simp only [Right,if_true] at right
  exact right.mpr (all _ (List.getElem_mem lt))

/-- The numbers of the measure of `g` at the values `e` of its parameters. -/
noncomputable def size (p : Program) (g : Func) (e : Nat → Image) : List Int :=
  g.decreases.map fun c => (mean p ⟨e,e,.unit,fun _ => .unit⟩ c).num

theorem sized {site : Option Nat} (ok : measure p E.old site σ g.decreases = some (gs,ts)) (env : σ.env E.old = E)
    (shown : Shows p ρ E ⟨ini,ini,.unit,fun _ => .unit⟩) : numbers p ρ ts = size p g ini := by
  have := congrArg (List.map Image.num) (measured ok (by rw [env]; exact shown))
  simpa [numbers,size,List.map_map,Function.comp_def] using this

/-- The arguments of a recursive call have a smaller measure. -/
theorem fallen (ok : falling p f entry site σ f (ts.map some) = some gs) (ends : f.mayDiverge = false) (good : Sound p true gs)
    (h : Holds p f ℓ ρ σ s) (past : Past p entry ini ρ) (len : ts.length = vs.length)
    (same : ∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → a.val p ρ = image v) :
    Less (size p f (inputs vs)) (size p f ini) := by
  simp only [falling,ends,and_self,decide_true,Bool.not_false,Bool.and_self,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨ds,new⟩,first,⟨es,old⟩,second,rfl⟩ := ok
  have yes : (descent new old).holds p ρ := good _ (List.mem_append_right _ (.head _)) (.inl rfl) ρ h.fine h.facts
  have a := sized (ini := inputs vs) (E := ⟨ts.map some,ts.map some,none,[]⟩) (σ := {σ with cur := ts.map some}) first rfl
    ⟨showsArgs len same,showsArgs len same,by simp,fun i t eq => by simp at eq⟩
  have b := sized (E := ⟨entry,entry,none,[]⟩) (σ := {σ with cur := entry}) second rfl
    ⟨past,past,by simp,fun i t eq => by simp at eq⟩
  have count := (congrArg List.length a).trans (List.length_map ..)
  have count' := (congrArg List.length b).trans (List.length_map ..)
  simp only [numbers,List.length_map] at count count'
  rw [← a,← b]
  exact lowered (count.trans count'.symm) yes

theorem separateApart {first last : List (Nat × Term)} (once : separate ((first ++ last).map (·.1)) = true) :
    ∀ l ∈ first.map (·.1), l ∉ last.map (·.1) := by
  induction first with
  | nil => simp
  | cons x first ih =>
    simp only [List.cons_append,List.map_cons,separate,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not,List.map_append,List.mem_append,not_or] at once
    intro l inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact once.1.2
    · exact ih (by simpa using once.2) l inside

/-- The result has no variable, or one at its type. -/
theorem outcomeCases {last : List (Nat × Term)} {rs : List Var} {ws : List Term}
    (ok : outcome p f site n dst ty = some (last,rs,ws)) : (dst = none ∧ last = [] ∧ rs = [] ∧ ws = []) ∨
      ∃ l d, dst = some l ∧ f.locals[l]? = some d ∧ d.ty = ty ∧ stored ty = true ∧ last = [(l,.var (.free n ty))] ∧ rs = [⟨n,ty,.reply site⟩] ∧
        wf p ty (.var (.free n ty)) = some ws := by
  cases dst with
  | none =>
    simp only [outcome,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,_,rfl,rfl,rfl⟩ := ok
    exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | some l =>
    simp only [outcome,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨d,decl,_,⟨type,plain⟩,ws',shapes,rfl,rfl,rfl⟩ := ok
    exact .inr ⟨l,d,rfl,decl,type,plain,rfl,rfl,shapes⟩

/-- An exclusive parameter is one of the loans, and the others are not. -/
theorem loanIff (known : passed p f σ g 0 g.params args = some ts) : exclusive g l = true ↔ ∃ q, (l,q) ∈ muts 0 args := by
  have keys := (passedKeys known).2
  have : l ∈ (muts 0 args).map (·.1) ↔ exclusive g l = true := by
    rw [keys,Calls.paramsMem]
    simp only [exclusive,Option.any_eq_true,decide_eq_true_eq,Nat.zero_add]
    constructor
    · rintro ⟨i,q,at',mode,rfl⟩; exact ⟨q,at',mode⟩
    · rintro ⟨q,at',mode⟩; exact ⟨l,q,at',mode,rfl⟩
  rw [← this]
  simp

/-- After a call the state has a valuation with the result and the final
    values, for which every new fact holds. -/
theorem repliedTo {out : Out} {looks : Calls.Loans} {back : Calls.Targets} (h : Holds p f ℓ ρ σ s) (old : σ.low n = true)
    (ok : replyTo p f entry site n vers σ dst g args ghosts = some out) :
    ghosts = [] ∧ (f.mayDiverge = true ∨ g.mayDiverge = false) ∧
    ∃ ts asks down τ, passed p f σ g 0 g.params args = some ts ∧
      demands p ⟨ts.map some,ts.map some,none,[]⟩ σ site g.requires = some asks ∧
      falling p f entry site σ g (ts.map some) = some down ∧ out.goals = asks ++ down ∧ out.next = some τ ∧ out.exits = [] ∧
      ∀ vs t v r u, Calls.lend p (Calls.elems p g) s 0 g.params args = some (vs,looks,back,t) → Static.Has p false g.ret v →
        Complete p g r → Spans p g vs r → Promises p g vs r v → Delivered back t r dst v u → typed p f u = true →
        ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ u := by
  simp only [replyTo,replyUsing,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,⟨⟨plain,endless'⟩,_⟩,ts,known,asks,demand,down,descend,last,rs,ws,result,xs,hs,after',finals',more,facts,
    first,cur,made,_,⟨⟨once,low⟩,low'⟩,ys,vers',renews,eqs,equal,rfl⟩ := ok
  refine ⟨List.isEmpty_iff.mp plain,endless',ts,asks,down,_,known,demand,descend,rfl,rfl,rfl,?_⟩
  intro vs t v r u given value complete spans post ⟨views,w,put,deliver⟩ shape
  obtain ⟨len',sees,live,firm',rfl,shorts,fits⟩ := lentSees (firm h.sim h.shape) known given
  have same : ∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → a.val p ρ = image v := fun i a v one two =>
    seesImage (sees i a v one two) (live v (List.mem_of_getElem? two))
  -- The result and the final values.
  let ds := (rs.map fun x => (x.ty,image v)) ++ (muts 0 args).map fun x => (typeAt g x.1,image (slot r x.1))
  let ρ1 := ρ.fill n ds
  have agree1 : Agree n ρ ρ1 := .fill
  have final : ∀ (j : Nat) k q d, (muts 0 args)[j]? = some (k,q) → g.locals[k]? = some d →
      (Term.var (.free (n+rs.length+j) d.ty)).val p ρ1 = image (slot r k) := by
    intro j k q d at' decl
    rw [Nat.add_assoc]
    refine fillAt ?_
    simp only [ds]
    rw [List.getElem?_append_right (by simp),List.getElem?_map]
    simp [at',typeAt,decl]
  have whole : ∀ k q d, (k,q) ∈ muts 0 args → g.locals[k]? = some d → Static.Has p false d.ty (slot r k) := fun k q d inside decl =>
    complete k d ((loanIff known).mpr ⟨q,inside⟩) decl
  have good : ∀ (j : Nat) k q d, (muts 0 args)[j]? = some (k,q) → g.locals[k]? = some d → Fit p true d.ty (image (slot r k)) := by
    intro j k q d at' decl
    have value := whole k q d (List.mem_of_getElem? at') decl
    obtain ⟨d',decl',ws,shapes⟩ := finalsShaped finals' j k q at'
    rw [decl] at decl'; cases decl'
    refine fitting shapes (Static.widen value) (Static.hasLive value) (imageSees value) fun t eq => ?_
    obtain ⟨a,here⟩ : ∃ a, ts[k]? = some a := by
      have low : k < ts.length := by
        rw [(passedKeys known).1]
        have : exclusive g k = true := (loanIff known).mpr ⟨q,List.mem_of_getElem? at'⟩
        obtain ⟨_,at',_⟩ := (Option.any_eq_true ..).mp this
        exact (List.getElem?_eq_some_iff.mp at').choose
      exact ⟨_,List.getElem?_eq_getElem low⟩
    have there := List.getElem?_eq_getElem (l := vs) (i := k) (by rw [← len']; exact (List.getElem?_eq_some_iff.mp here).choose)
    rw [spans k _ d ((loanIff known).mpr ⟨q,List.mem_of_getElem? at'⟩) there decl (by rw [eq]; rfl)]
    exact (shorts k a _ d t here there (by simpa using decl) eq).1
  -- An exclusive slice keeps its length.
  have span : ∀ (j : Nat) k q d a t, (muts 0 args)[j]? = some (k,q) → g.locals[k]? = some d → ts[k]? = some a → d.ty = .Slice t →
      ((Term.var (.free (n+rs.length+j) d.ty)).val p ρ1).children.length = (a.val p ρ1).children.length := by
    intro j k q d a t at' decl here eq
    have there := List.getElem?_eq_getElem (l := vs) (i := k) (by rw [← len']; exact (List.getElem?_eq_some_iff.mp here).choose)
    rw [final j k q d at' decl,← Term.sameVal (passedLow old known a (List.mem_of_getElem? here)) agree1,
      (shorts k a _ d t here there (by simpa using decl) eq).2,
      ← spans k _ d ((loanIff known).mpr ⟨q,List.mem_of_getElem? at'⟩) there decl (by rw [eq]; rfl)]
    have value := whole k q d (List.mem_of_getElem? at') decl
    rw [eq] at value
    generalize slot r k = x at value
    cases value with
    | gap no => cases no
    | slice => simp [image,Image.children,label,Value.children]
  have cases' := outcomeCases result
  have fine1 : Typed p ρ1 := by
    refine h.fine.fill fun x inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨y,here,rfl⟩ := List.mem_map.mp inside
      rcases cases' with ⟨_,_,rfl,_⟩ | ⟨_,_,_,_,_,plain,_,rfl,shapes⟩
      · simp at here
      · simp at here; subst here
        exact (fitting shapes (Static.widen value) (Static.hasLive value) (imageSees value) (noSlice plain)).loose
    · obtain ⟨⟨k,q⟩,here,rfl⟩ := List.mem_map.mp inside
      obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp here
      obtain ⟨d,decl,_⟩ := finalsShaped finals' j k q at'
      have := (good j k q d at' decl).loose
      simpa [typeAt,decl] using this
  have front : ∀ x ∈ last, x.2.val p ρ1 = image v ∧ ∃ d, dst = some x.1 ∧ f.locals[x.1]? = some d ∧ Fit p true d.ty (image v) := by
    intro x inside
    rcases cases' with ⟨_,rfl,_⟩ | ⟨l,d,rfl,decl,type,plain,rfl,rfl,shapes⟩
    · simp at inside
    · simp at inside; subst inside
      refine ⟨fillAt (j := 0) rfl,d,rfl,decl,?_⟩
      rw [type]; exact fitting shapes (Static.widen value) (Static.hasLive value) (imageSees value) (noSlice plain)
  have shown : Shows p ρ1 ⟨after',ts.map some,last.head?.map (·.2),[]⟩ ⟨finals g (inputs vs) r,inputs vs,image v,fun _ => .unit⟩ := by
    have same' : ∀ (l : Nat) a, (ts.map some)[l]? = some (some a) → a.val p ρ1 = inputs vs l := by
      refine showsArgs len' fun i a v here there => ?_
      rw [← Term.sameVal (passedLow old known a (List.mem_of_getElem? here)) agree1]
      exact same i a v here there
    refine ⟨fun l a at' => ?_,same',fun a eq => ?_,fun i t eq => by simp at eq⟩
    · rcases finalsEnv finals' at' with ⟨j,q,d,here,decl,rfl⟩ | ⟨far,here⟩
      · have : exclusive g l = true := (loanIff known).mpr ⟨q,List.mem_of_getElem? here⟩
        simp only [finals,this,if_true]
        exact final j l q d here decl
      · have : exclusive g l = false := by
          cases eq : exclusive g l with
          | false => rfl
          | true => obtain ⟨q,inside⟩ := (loanIff known).mp eq; exact absurd inside (far q)
        simp only [finals,this,Bool.false_eq_true,if_false]
        exact same' l a here
    · obtain ⟨x,at',rfl⟩ := Option.map_eq_some_iff.mp eq
      exact (front x (List.mem_of_head? at')).1
  have learned : ∀ x ∈ ws ++ hs ++ more, x.holds p ρ1 := by
    intro x inside
    simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · rcases cases' with ⟨_,_,_,rfl⟩ | ⟨l,d,_,_,_,plain,_,rfl,shapes⟩
      · simp at inside
      · refine wfHolds shapes rfl ?_ x inside
        rw [show (Term.var (.free n g.ret)).val p ρ1 = image v from fillAt (j := 0) rfl]
        exact fitting shapes (Static.widen value) (Static.hasLive value) (imageSees value) (noSlice plain)
    · refine finalsHold finals' (fun j k q d at' decl => ?_) (fun k q a d inside at' decl => ?_) span x inside
      · rw [final j k q d at' decl]; exact good j k q d at' decl
      · rw [← Term.sameVal (passedLow old known a (List.mem_of_getElem? at')) agree1]
        exact fits k q a d (by simpa using inside) at' (by simpa using decl)
    · exact granted facts shown post x inside
  -- The store of the caller.
  have lowered' : ∀ l a, Sym.at (σ.moved (valued args)) l = some a → a.low n = true := fun l a at' => Sym.lowAt (movedLow old) at'
  have begun : Firm p f ρ1 (σ.moved (valued args)).cur t := (firm'.less fun l a at' => movedLess at').keep lowered' agree1
  obtain ⟨firm2,reals,less,_⟩ := restored begun ((movedLong h.long).keep lowered' agree1) made (fun j k q d at' decl => by
    refine ⟨?_,?_,fun a t here eq => span j k q d a t at' decl here eq⟩
    · rw [final j k q d at' decl]; exact good j k q d at' decl
    · rw [final j k q d at' decl]; exact imageSees (whole k q d (List.mem_of_getElem? at') decl)) put
  have others : ∀ l, l ∉ last.map (·.1) → u.locals[l]? = w.locals[l]? := by
    intro l far
    rcases cases' with ⟨rfl,_⟩ | ⟨k,_,rfl,_,_,_,rfl,_⟩
    · exact congrArg (·[l]?) deliver
    · obtain ⟨z,put',eq⟩ := deliver
      rw [eq,Static.slotNe put' (by simpa using far)]
  have real : ∀ x ∈ first ++ last, Real p f u x.1 (x.2.val p ρ1) := by
    intro x inside
    rcases List.mem_append.mp inside with here | here
    · obtain ⟨c,y,decl,slot',rest⟩ := (reals x here).1
      refine ⟨c,y,decl,?_,rest⟩
      rw [others x.1 fun far => ?_]; · exact slot'
      exact separateApart once x.1 (List.mem_map_of_mem here) far
    · obtain ⟨eq,d,rfl,decl,fit⟩ := front x here
      obtain ⟨z,put',eq'⟩ := deliver
      exact ⟨d,v,decl,by rw [eq']; exact Static.slotEq put',by rw [eq]; exact fit,by rw [eq]; exact imageSees value⟩
  -- The new versions.
  generalize eq : ((first ++ last).map (·.1)).mergeSort (fun a b => decide (a ≤ b)) = ls at *
  have lsMem : ∀ l, l ∈ ls ↔ ∃ x ∈ first ++ last, x.1 = l := by
    intro l; rw [← eq,(List.mergeSort_perm _ _).mem_iff]; simp only [List.mem_map]
  let W := fun l => (((first ++ last).lookup l).map (·.val p ρ1)).getD .unit
  have value' : ∀ x ∈ first ++ last, W x.1 = x.2.val p ρ1 := fun x inside => by simp [W,lookupOnly once inside]
  let ρ2 := ρ1.fill (n+rs.length+xs.length) (ls.map fun l => (typeAt f l,W l))
  have agree2 : Agree (n+rs.length+xs.length) ρ1 ρ2 := .fill
  have agree3 : Agree n ρ1 ρ2 := agree2.less (by omega)
  have news : ∀ l ∈ ls, Real p f u l (W l) := by
    intro l inside
    obtain ⟨x,here,rfl⟩ := (lsMem l).mp inside
    rw [value' x here]; exact real x here
  have spanned : ∀ x ∈ first ++ last, ∀ c ty, f.locals[x.1]? = some c → c.ty = .Slice ty → (x.2.val p ρ1).children.length = ℓ x.1 := by
    intro x inside c ty decl slice
    rcases List.mem_append.mp inside with here | here
    · exact (reals x here).2 c ty decl slice
    · rcases cases' with ⟨_,rfl,_⟩ | ⟨l,d,_,decl',type,plain,rfl,_,_⟩
      · simp at here
      · simp at here; subst here
        rw [decl] at decl'; cases decl'
        rw [← type,slice] at plain; cases plain
  refine ⟨ρ2,agree1.trans agree3,?_,fun x inside => ?_,fun l a at' => ?_,shape,fun l a c ty at' decl slice => ?_⟩
  · refine fine1.fill fun x inside => ?_
    obtain ⟨l,here,rfl⟩ := List.mem_map.mp inside
    obtain ⟨c,_,decl,_,fit,_⟩ := news l here
    simpa [typeAt,decl] using fit.loose
  · simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · exact factsMove old (agree1.trans agree3) h.facts x inside
    · exact (Term.sameHolds (List.all_eq_true.mp low x (by simpa only [List.mem_append] using inside)) agree2).mp
        (learned x (by simpa only [List.mem_append] using inside))
    · obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨len,each⟩ := mapsTo equal
      have lt : j < (first ++ last).length := len ▸ (List.getElem?_eq_some_iff.mp at').choose
      have here := List.getElem?_eq_getElem lt
      obtain ⟨b,named,rfl⟩ := Option.map_eq_some_iff.mp (each j _ x here at')
      have inside' := List.getElem_mem lt
      generalize (first ++ last)[j] = y at *
      rw [Term.holdsEq,renamedVal named ((lsMem _).mpr ⟨y,inside',rfl⟩),value' y inside']
      exact Term.sameVal (List.all_eq_true.mp low' y inside') agree2
  · rcases installedAt at' with ⟨inside,named⟩ | ⟨far,at'⟩
    · rw [renamedVal named inside]; exact news l inside
    · obtain ⟨c,y,decl,slot',fit,seen⟩ := firm2.sim l a at'
      have keep := Term.sameVal (p := p) (lowered' l a (less l a at')) agree3
      refine ⟨c,y,decl,?_,keep ▸ fit,keep ▸ seen⟩
      rw [others l fun here => far ?_]; · exact slot'
      obtain ⟨x,here,eq'⟩ := List.mem_map.mp here
      exact (lsMem l).mpr ⟨x,List.mem_append_right _ here,eq'⟩
  · rcases installedAt at' with ⟨inside,named⟩ | ⟨far,at'⟩
    · rw [renamedVal named inside]
      obtain ⟨x,here,rfl⟩ := (lsMem l).mp inside
      rw [value' x here]; exact spanned x here c ty decl slice
    · have at' := less l a at'
      rw [← Term.sameVal (p := p) (lowered' l a at') (agree1.trans agree3)]
      exact h.long l a c ty (movedLess at') decl slice

theorem replied {out : Out} {looks : Calls.Loans} {back : Calls.Targets} (h : Holds p f ℓ ρ σ s) (old : σ.low n = true)
    (ok : reply p f entry site n vers σ dst i args ghosts = some out) (fn : p.fns[i]? = some g) :
    ghosts = [] ∧ g.body.isSome = true ∧ (f.mayDiverge = true ∨ g.mayDiverge = false) ∧
    ∃ ts asks down τ, passed p f σ g 0 g.params args = some ts ∧
      demands p ⟨ts.map some,ts.map some,none,[]⟩ σ site g.requires = some asks ∧
      falling p f entry site σ g (ts.map some) = some down ∧ out.goals = asks ++ down ∧ out.next = some τ ∧ out.exits = [] ∧
      ∀ vs t v r u, Calls.lend p (Calls.elems p g) s 0 g.params args = some (vs,looks,back,t) → Static.Has p false g.ret v →
        Complete p g r → Spans p g vs r → Promises p g vs r v → Delivered back t r dst v u → typed p f u = true →
        ∃ ρ', Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ u := by
  simp only [reply,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,body,given⟩ := ok
  obtain ⟨plain,rest⟩ := repliedTo (looks := looks) (back := back) h old given
  exact ⟨plain,body,rest⟩

theorem called (finite : L.tot = true → f.mayDiverge = false) (falls : ∀ vs, Less (size p f (inputs vs)) (size p f ini) → L.low vs)
    (within : L.may i) : Steps L entry ini ⟨.Call dst (.Fn i) args ghosts,site,span⟩
    (stmt p f entry ⟨.Call dst (.Fn i) args ghosts,site,span⟩) := by
  intro c vers σ o N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands c0 top
  simp only [stmt] at ok
  split at ok <;> try contradiction
  rename_i old
  simp only [action] at ok
  split at ok
  · rename_i event out
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    refine L.print top found out fun n' c' step at' =>
      (lands n' step.le).next σ ?_ s ⟨ρ,agree,h⟩ c' at'
    obtain ⟨_,_,ok⟩ := ok
    cases event <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    · obtain ⟨_,_,rfl⟩ := ok; rfl
    · obtain ⟨_,_,_,_,rfl⟩ := ok; rfl
    · simp at ok
  split at ok
  · rename_i read
    obtain ⟨g,fn,target⟩ := (Option.any_eq_true ..).mp read
    obtain ⟨l,rfl,rfl,rfl,_,decl⟩ := Calls.readParts target
    obtain ⟨_,ps,locals,ret,_,post,_⟩ := Calls.byteDeclParts decl
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,fn,Option.some.injEq] at ok
    obtain ⟨_,_,_,rfl,reply'⟩ := ok
    obtain ⟨_,_,_,_,_,τ,_,_,_,_,next',_,rest⟩ := repliedTo (looks := []) (back := []) h old reply'
    refine L.input top found read fun b t typedByte stored shape n' c' step at' => ?_
    have given : Calls.lend p (Calls.elems p g) s 0 g.params [] = some ([],[],[],s) := by rw [ps]; rfl
    have complete : Complete p g s := by simp [Complete,locals]
    have spans : Spans p g [] s := by simp [Spans]
    have promises : Promises p g [] s (Calls.byteValue b) := by simp [Promises,Post,post]
    have delivered : Delivered [] s s (some l) (Calls.byteValue b) t := ⟨[],s,rfl,t,stored,rfl⟩
    have value : Static.Has p false g.ret (Calls.byteValue b) := by rw [ret]; exact typedByte
    obtain ⟨ρ',more,holds⟩ := rest [] s _ s t given value complete spans promises delivered shape
    exact (lands n' step.le).next _ next' t ⟨ρ',agree.trans (more.less base.le),holds⟩ c' at'
  obtain ⟨g,fn⟩ : ∃ g, p.fns[i]? = some g := by
    cases fn : p.fns[i]? with
    | some g => exact ⟨g,rfl⟩
    | none => simp [reply,fn] at ok
  obtain ⟨rfl,body,endless',ts,asks,down,τ,known,demand,descend,goals',next',_,_⟩ :=
    replied (looks := []) (back := []) h old ok fn
  rw [goals'] at good
  refine L.call top found fn body within fun vs looks back t given => ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,next'',_,rest⟩ := replied (looks := looks) (back := back) h old ok fn
  rw [next'] at next''; cases next''
  obtain ⟨len',sees,live,_,_,shorts,_⟩ := lentSees (firm h.sim h.shape) known given
  have same : ∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → a.val p ρ = image v := fun i a v one two =>
    seesImage (sees i a v one two) (live v (List.mem_of_getElem? two))
  have within : Within p g vs := fun k v d ty at' decl eq => by
    have here := List.getElem?_eq_getElem (l := ts) (i := k) (by rw [len']; exact (List.getElem?_eq_some_iff.mp at').choose)
    exact (shorts k _ v d ty here at' (by simpa using decl) eq).1
  refine ⟨⟨within,demanded demand good.left h ⟨showsArgs len' same,showsArgs len' same,by simp,fun i t eq => by simp at eq⟩⟩,fun t => ?_,
    fun v r u value complete spans post deliver shape n' c' step at' => ?_⟩
  · have ends := finite t
    refine ⟨by simpa [ends] using endless',fun eq => falls vs ?_⟩
    cases eq
    exact fallen descend ends (t ▸ good.right) h (base.past ρ agree) len' same
  · obtain ⟨ρ',more,holds⟩ := rest vs t v r u given value complete spans post deliver shape
    exact (lands n' step.le).next _ next' u ⟨ρ',agree.trans (more.less base.le),holds⟩ c' at'

#print axioms called
end Makoto.S1.Raw.Full.Goal
