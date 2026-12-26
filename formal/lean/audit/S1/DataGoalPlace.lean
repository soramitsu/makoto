import DataGoalModel

/-! Paths. The term of a place denotes the value that the semantics finds
    there, and a rebuilt root denotes the store after a write. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

variable {p : Program} {f : Func} {ρ : Valuation} {σ τ : Sym} {s t : Store} {i j k l root : Nat} {ty sty : Ty}
variable {a b new : Term} {d e : Image} {back : Bool} {v w x y c : Value} {q r : List Proj} {acc pi : List Nat} {out : Ty × Term}

theorem indexed' (h : Sim p f ρ σ.cur s) (below : Below t s) (at' : σ.at l = some b) (seen : t.nat l = some i) :
    b.val p ρ = .int i := by
  simp only [Store.nat,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
  obtain ⟨v,slot,seen⟩ := seen
  split at seen <;> try contradiction
  rename_i n
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,pos,rfl⟩ := seen
  obtain ⟨_,w,_,slot',_,seen⟩ := h l b at'
  rw [below l _ slot (by simp [Value.kind])] at slot'
  cases slot'
  rw [seesNumber seen,Int.toNat_of_nonneg pos]

theorem seesSet {la : Label} {ka : Kind} {ds : List Image} {vs : List Value} (same : label ka = some la)
    (len : ds.length = vs.length) (all : ∀ (i : Nat) d v, ds[i]? = some d → vs[i]? = some v → Sees d v)
    (part : Sees e c) : Sees (.node la (ds.set i e)) (.node ka (vs.set i c)) := by
  refine .node same (by simpa using len) fun m d v at' at'' => ?_
  rw [List.getElem?_set] at at' at''
  split at at'
  · rename_i eq; subst eq
    rw [if_pos rfl] at at''
    split at at' <;> split at at'' <;> simp only [Option.some.injEq,reduceCtorEq] at at' at''
    subst at' at''; exact part
  · rename_i ne
    rw [if_neg ne] at at''
    exact all m d v at' at''

/-- A property of the entries of a list after one is replaced. -/
theorem setAll {α β : Type} {R : β → α → Prop} {xs : List α} {ts : List β} {z : α} {g : β} (at' : ts[i]? = some g)
    (good : R g z) (all : ∀ (j : Nat) x g, xs[j]? = some x → ts[j]? = some g → R g x) :
    ∀ (j : Nat) x g, (xs.set i z)[j]? = some x → ts[j]? = some g → R g x := by
  intro j x g' here there
  rw [List.getElem?_set] at here
  split at here
  · rename_i eq; subst eq
    split at here <;> simp only [Option.some.injEq,reduceCtorEq] at here
    subst here
    rw [at'] at there; cases there; exact good
  · exact all j x g' here there

theorem opening {ka : Kind} {n : Nat} (opens : Static.Opens t root acc ka n q i) :
    (∃ id, ka = .record id ∧ q = [.Field i]) ∨ (∃ id, ka = .box id ∧ n = 1 ∧ q = [.Deref] ∧ i = 0) ∨
    (∃ l, ka.row = true ∧ q = [.Index l] ∧ t.nat l = some i) ∨
    (∃ id e, ka = .variant id e ∧ q = [.Variant e,.Field i]) ∨
    (ka = .some ∧ n = 1 ∧ q = [.Variant 1,.Field 0] ∧ i = 0) ∨ ∃ lo hi, ka.row = true ∧ q = [.Range lo hi] := by
  unfold Static.Opens at opens
  split at opens
  · subst opens; exact .inl ⟨_,rfl,rfl⟩
  · exact .inr (.inl ⟨_,rfl,rfl,rfl,opens⟩)
  · obtain ⟨rfl,rfl⟩ := opens; exact .inr (.inr (.inr (.inl ⟨_,_,rfl,rfl⟩)))
  · obtain ⟨rfl,rfl,rfl⟩ := opens; exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))))
  · exact .inr (.inr (.inl ⟨_,opens.1,rfl,opens.2.1⟩))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,_,opens.1,rfl⟩))))
  · contradiction

theorem descend {xs : List Value} {ka : Kind} (h : Sim p f ρ σ.cur s) (below : Below t s)
    (opens : Static.Opens t root acc ka xs.length q i) (child : xs[i]? = some c)
    (known : project p σ ty a (q ++ r) = some out) (fit : Fit p true ty (a.val p ρ))
    (seen : Sees (a.val p ρ) (.node ka xs)) (typed : Static.Has p true ty (.node ka xs)) :
    ∃ sty b, project p σ sty b r = some out ∧ Fit p true sty (b.val p ρ) ∧ Sees (b.val p ρ) c ∧ Static.Has p true sty c ∧
      ∀ v new, rebuild p back σ ty a (q ++ r) v = some new → ∃ inner, rebuild p back σ sty b r v = some inner ∧
        ∀ c', Fit p true sty (inner.val p ρ) → Sees (inner.val p ρ) c' →
          Fit p true ty (new.val p ρ) ∧ Sees (new.val p ρ) (.node ka (xs.set i c')) := by
  have valid := (List.getElem?_eq_some_iff.mp child).choose
  rcases opening opens with
    ⟨id,rfl,rfl⟩ | ⟨id,rfl,one,rfl,rfl⟩ | ⟨l,row,rfl,seen'⟩ | ⟨id,e,rfl,rfl⟩ | ⟨rfl,one,rfl,rfl⟩ | ⟨lo,hi,_,rfl⟩
  · cases typed with
    | refined => simp [project] at known
    | record found len all =>
      obtain ⟨ds,eq,size,each⟩ := seesNode rfl seen
      rw [eq] at fit
      cases fit with
      | record found' len' all' =>
        rw [found] at found'; cases found'
        simp only [List.cons_append,List.nil_append,project,fieldType,found,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at known
        obtain ⟨_,⟨g,at',rfl⟩,known⟩ := known
        have here := List.getElem?_eq_getElem (l := ds) (i := i) (by omega)
        have val : (Term.field id i a).val p ρ = ds[i] := by rw [Term.valField,eq]; simp [here]
        refine ⟨g.ty,_,known,by rw [val]; exact all' i _ g here at',by rw [val]; exact each i _ c here child,
          all i c g child at',fun v new made => ?_⟩
        simp only [List.cons_append,List.nil_append,rebuild,fieldType,found,at',Option.map_some,Option.bind_eq_bind,
          Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
        obtain ⟨inner,made,rfl⟩ := made
        refine ⟨inner,made,fun c' good part => ?_⟩
        rw [Term.valUpdate,eq]
        exact ⟨.record found (by simpa using len') (setAll (R := fun g x => Fit p true g.ty x) at' good all'),
          seesSet rfl size each part⟩
  · match xs,one,child with
    | [z],_,child =>
      cases child
      cases typed with
      | refined => simp [project] at known
      | box inner =>
        have part := seesBox seen
        cases fit with
        | box fit =>
          refine ⟨_,a,by simpa [project] using known,fit,part,inner,fun v new made => ?_⟩
          simp only [List.cons_append,List.nil_append,rebuild] at made
          exact ⟨new,made,fun c' good part => ⟨.box good,by simpa using Sees.box part⟩⟩
  · cases typed with
    | gap | unit | bit | number | box | none | some | record | variant => simp [Kind.row] at row
    | vec | refined => simp [project] at known
    | @array u _ all =>
      obtain ⟨ds,eq,size,each⟩ := seesNode rfl seen
      rw [eq] at fit
      cases fit with
      | list len' all' =>
        simp only [List.cons_append,List.nil_append,project,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
        obtain ⟨b,at',known⟩ := known
        have num := indexed' h below at' seen'
        have here := List.getElem?_eq_getElem (l := ds) (i := i) (by omega)
        have val : (Term.get u a b).val p ρ = ds[i] := by rw [Term.valGet,eq,num]; simp [nth,here]
        refine ⟨_,_,known,by rw [val]; exact all' _ (List.getElem_mem _),by rw [val]; exact each i _ c here child,
          all c (List.mem_of_getElem? child),fun v new made => ?_⟩
        simp only [List.cons_append,List.nil_append,rebuild,at',Option.bind_eq_bind,Option.bind_some,
          Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
        obtain ⟨inner,made,rfl⟩ := made
        refine ⟨inner,made,fun c' good part => ?_⟩
        rw [Term.valSet,eq,num]
        have : replace ds (i : Int) (inner.val p ρ) = ds.set i (inner.val p ρ) := by simp [replace]
        rw [Image.childrenNode,Image.numInt,this]
        refine ⟨.list (fun _ => by simpa using len' rfl) fun x inside => ?_,seesSet rfl size each part⟩
        rcases List.mem_or_eq_of_mem_set inside with old | rfl
        · exact all' x old
        · exact good
    | @slice u _ _ all =>
      obtain ⟨ds,eq,size,each⟩ := seesNode rfl seen
      rw [eq] at fit
      cases fit with
      | slice len' all' =>
        simp only [List.cons_append,List.nil_append,project,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
        obtain ⟨b,at',known⟩ := known
        have num := indexed' h below at' seen'
        have here := List.getElem?_eq_getElem (l := ds) (i := i) (by omega)
        have val : (Term.get u a b).val p ρ = ds[i] := by rw [Term.valGet,eq,num]; simp [nth,here]
        refine ⟨_,_,known,by rw [val]; exact all' _ (List.getElem_mem _),by rw [val]; exact each i _ c here child,
          all c (List.mem_of_getElem? child),fun v new made => ?_⟩
        simp only [List.cons_append,List.nil_append,rebuild,at',Option.bind_eq_bind,Option.bind_some,
          Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
        obtain ⟨inner,made,rfl⟩ := made
        refine ⟨inner,made,fun c' good part => ?_⟩
        rw [Term.valSet,eq,num]
        have : replace ds (i : Int) (inner.val p ρ) = ds.set i (inner.val p ρ) := by simp [replace]
        rw [Image.childrenNode,Image.numInt,this]
        refine ⟨.slice (fun _ => by simpa using len' rfl) fun x inside => ?_,seesSet rfl size each part⟩
        rcases List.mem_or_eq_of_mem_set inside with old | rfl
        · exact all' x old
        · exact good
  · cases typed with
    | refined => simp [project,partTypes] at known
    | @variant _ _ g' _ found low len all =>
      obtain ⟨ds,eq,size,each⟩ := seesNode rfl seen
      rw [eq] at fit
      cases fit with
      | variant found' _ len' all' =>
        rw [found] at found'; cases found'
        simp only [List.cons_append,List.nil_append,project,partTypes,found,low,if_true,Option.bind_eq_bind,
          Option.bind_some,Option.bind_eq_some_iff,Fields] at known
        obtain ⟨g,at',known⟩ := known
        have vals : ∀ m, (lt : m < ds.length) → (Term.payload (.Enum id) e m a).val p ρ = ds[m] := by
          intro m lt; rw [Term.valPayload,eq]; simp [chosen,List.getElem?_eq_getElem lt]
        have lt : i < ds.length := by omega
        have here := List.getElem?_eq_getElem lt
        refine ⟨g,_,known,by rw [vals i lt]; exact all' i _ g here at',by rw [vals i lt]; exact each i _ c here child,
          all i c g child at',fun v new made => ?_⟩
        simp only [List.cons_append,List.nil_append,rebuild,partTypes,found,low,if_true,Option.bind_eq_bind,
          Option.bind_some,Fields,at',Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
        obtain ⟨inner,made,rfl⟩ := made
        refine ⟨inner,made,fun c' good part => ?_⟩
        have : ((chain ((List.range ((g'.payloads[e]?).getD []).length).map fun m =>
            if m = i then inner else .payload (.Enum id) e m a)).val p ρ).children = ds.set i (inner.val p ρ) := by
          rw [chainVal,← len']
          apply List.ext_getElem (by simp)
          intro m one two
          simp only [List.length_map,List.length_range] at one
          simp only [List.getElem_map,List.getElem_range,List.getElem_set]
          by_cases eq : m = i
          · simp [eq]
          · rw [if_neg eq,if_neg (Ne.symm eq),vals m one]
        rw [Term.valNode,this]
        exact ⟨.variant found low (by simpa using len') (setAll (R := fun g x => Fit p true g x) at' good all'),
          seesSet rfl size each part⟩
  · match xs,one,child with
    | [z],_,child =>
      cases child
      cases typed with
      | refined => simp [project,partTypes] at known
      | some inner =>
        obtain ⟨ds,eq,size,each⟩ := seesNode rfl seen
        obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp size
        rw [eq] at fit
        cases fit with
        | some fit =>
          simp only [List.cons_append,List.nil_append,project,partTypes,Nat.one_ne_zero,if_true,if_false,
            Option.bind_eq_bind,Option.bind_some,List.getElem?_cons_zero] at known
          have val : ∀ g, (Term.payload g 1 0 a).val p ρ = e := by intro g; rw [Term.valPayload,eq]; simp [chosen]
          refine ⟨_,_,known,by rw [val]; exact fit,by rw [val]; exact each 0 _ _ rfl rfl,inner,fun v new made => ?_⟩
          simp only [List.cons_append,List.nil_append,rebuild,partTypes,Nat.one_ne_zero,if_true,if_false,
            Option.bind_eq_bind,Option.bind_some,List.getElem?_cons_zero,Option.bind_eq_some_iff,Option.pure_def,
            Option.some.injEq] at made
          obtain ⟨inner,made,rfl⟩ := made
          refine ⟨inner,made,fun c' good part => ?_⟩
          simp only [Term.valNode,Term.valCons,Term.valNil,Image.childrenNode]
          exact ⟨.some good,seesSet (i := 0) rfl rfl each part⟩
  · simp [project] at known

/-- The term of a place denotes the value at the end of the walk. -/
theorem walked (h : Sim p f ρ σ.cur s) (below : Below t s) (go : Static.Walk t root acc v q pi x)
    (known : project p σ ty a q = some out) (fit : Fit p true ty (a.val p ρ)) (seen : Sees (a.val p ρ) v)
    (typed : Static.Has p true ty v) :
    Fit p true out.1 (out.2.val p ρ) ∧ Sees (out.2.val p ρ) x ∧ Static.Has p true out.1 x := by
  induction go generalizing ty a with
  | here => simp only [project,Option.some.injEq] at known; subst known; exact ⟨fit,seen,typed⟩
  | step opens child _ ih =>
    obtain ⟨_,_,known,fit,seen,typed,_⟩ := descend (back := false) h below opens child known fit seen typed
    exact ih known fit seen typed

/-- The rebuilt root denotes the value after a write at the end of the walk. -/
theorem rebuilt (h : Sim p f ρ σ.cur s) (below : Below t s) (go : Static.Walk t root acc v q pi x)
    (known : project p σ ty a q = some out) (fit : Fit p true ty (a.val p ρ)) (seen : Sees (a.val p ρ) v)
    (typed : Static.Has p true ty v) (made : rebuild p back σ ty a q b = some new) (good : Fit p true out.1 (b.val p ρ))
    (part : Sees (b.val p ρ) y) (write : patch pi v y = some w) :
    Fit p true ty (new.val p ρ) ∧ Sees (new.val p ρ) w := by
  induction go generalizing ty a new w with
  | here =>
    simp only [project,Option.some.injEq] at known
    simp only [rebuild,Option.some.injEq] at made
    subst known made
    cases write
    exact ⟨good,part⟩
  | step opens child _ ih =>
    obtain ⟨_,_,known,fit,seen,typed,back⟩ := descend h below opens child known fit seen typed
    obtain ⟨inner,made,back⟩ := back _ _ made
    simp only [patch,child,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at write
    obtain ⟨next,write,rfl⟩ := write
    obtain ⟨fit,seen⟩ := ih known fit seen typed made write
    exact back next fit seen

/-- A write keeps the agreement if the new part agrees with whatever the old
    one agreed with. -/
theorem refit (seen : Sees d v) (at' : get pi v = some x) (part : ∀ e, Sees e x → Sees e y)
    (write : patch pi v y = some w) : Sees d w := by
  induction pi generalizing d v w with
  | nil => cases at'; cases write; exact part d seen
  | cons i pi ih =>
    cases v with
    | node k xs =>
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at write
      obtain ⟨c,child,next,write,rfl⟩ := write
      simp only [get,child,Option.bind_eq_bind,Option.bind_some] at at'
      cases seen with
      | gap => simp at child
      | box inner =>
        cases i <;> simp at child
        subst child
        exact .box (ih inner at' write)
      | @node la _ ds _ same len all =>
        have lt := (List.getElem?_eq_some_iff.mp child).choose
        have here := List.getElem?_eq_getElem (l := ds) (i := i) (by omega)
        have := seesSet (i := i) same len all (ih (all i _ c here child) at' write)
        rwa [List.set_getElem_self] at this

/-- A hole keeps the agreement. -/
theorem holed (seen : Sees d v) (at' : get pi v = some x) (write : patch pi v empty = some w) : Sees d w :=
  refit seen at' (fun _ _ => .gap) write

/-- Holes in place of neighbouring elements keep the agreement. -/
theorem holes {ka : Kind} {xs : List Value} {lo hi : Nat} (row : ka.row = true) (le : lo ≤ hi) (inside : hi ≤ xs.length)
    (seen : Sees e (.node ka xs)) :
    Sees e (.node ka (xs.take lo ++ List.replicate (hi-lo) empty ++ xs.drop hi)) := by
  generalize same : Value.node ka xs = v at seen
  cases seen with
  | gap => simp only [empty,Value.node.injEq] at same; obtain ⟨rfl,_⟩ := same; cases row
  | box => cases same; cases row
  | node lab len all =>
    cases same
    refine .node lab (by simp; omega) fun i d v at' at'' => ?_
    rw [List.append_assoc,List.getElem?_append,List.length_take,Nat.min_eq_left (by omega)] at at''
    split at at''
    · rename_i low
      rw [List.getElem?_take_of_lt low] at at''
      exact all i d v at' at''
    · rename_i low
      rw [List.getElem?_append,List.length_replicate] at at''
      split at at''
      · rename_i mid
        rw [List.getElem?_replicate_of_lt mid] at at''
        cases at''; exact .gap
      · rename_i mid
        rw [List.getElem?_drop,show hi+(i-lo-(hi-lo)) = i by omega] at at''
        exact all i d v at' at''

/-- What `locate` finds, with the slot of the root. -/
theorem located {o : Value × List Nat × Value} {q : Place} (ok : locate t q = some o) :
    t.locals[q.localId]? = some o.1 ∧ Static.Walk t q.localId [] o.1 q.proj o.2.1 o.2.2 := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨root,at',path,go,x,seen,rfl⟩ := ok
  obtain ⟨pi,y,eq,walk⟩ := Static.walks go
  rw [List.nil_append] at eq; subst eq
  rw [Static.reads walk] at seen; cases seen
  exact ⟨at',walk⟩

/-- The value at a place, seen through its term. -/
theorem placed {o : Value × List Nat × Value} {q : Place} (h : Sim p f ρ σ.cur s) (shape : typed p f s = true)
    (known : place p f σ q = some out) (ok : locate s q = some o) :
    Fit p true out.1 (out.2.val p ρ) ∧ Sees (out.2.val p ρ) o.2.2 ∧ Static.Has p true out.1 o.2.2 := by
  obtain ⟨slot,walk⟩ := located ok
  simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
  obtain ⟨c,decl,a,at',known⟩ := known
  obtain ⟨_,_,decl',slot',fit,seen⟩ := h _ a at'
  rw [decl] at decl'; cases decl'
  rw [slot] at slot'; cases slot'
  exact walked h .refl walk known fit seen (slotHas shape slot decl)

/-- A place with a term has no range. -/
theorem projectSolo (known : project p σ ty a q = some out) : Static.solo q = true := by
  induction ty, a, q using project.induct generalizing out with
  | case1 => rfl
  | case2 i a j rest ih | case3 t a rest ih | case6 ty a k j rest ih =>
    simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    simp only [Static.solo,List.all_cons,Bool.true_and]
    first
    | exact ih known
    | (obtain ⟨_,_,known⟩ := known; exact ih _ known)
    | (obtain ⟨_,_,_,_,known⟩ := known; exact ih _ known)
  | case4 t _ a l rest ih | case5 t a l rest ih =>
    simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨_,_,known⟩ := known
    simp only [Static.solo,List.all_cons,Bool.true_and]
    exact ih _ known
  | case7 => simp [project] at known

/-- The row at such a place is the whole array that is there. -/
theorem placedRow {w : Row} {q : Place} (h : Sim p f ρ σ.cur s) (shape : typed p f s = true)
    (known : place p f σ q = some out) (ok : rowAt s q = some w) :
    Fit p true out.1 (out.2.val p ρ) ∧ Sees (out.2.val p ρ) (.node w.kind w.elems) ∧
      Static.Has p true out.1 (.node w.kind w.elems) ∧ w.kind.row = true ∧ w.lo = 0 ∧ w.hi = w.elems.length := by
  have one : Static.solo q.proj = true := by
    simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨_,_,_,_,known⟩ := known
    exact projectSolo known
  simp only [rowAt,Static.singleCut one,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨root,path,v⟩,found,_,row,rfl⟩ := ok
  obtain ⟨fit,seen,typed⟩ := placed h shape known found
  have same : Value.node v.kind v.children = v := by cases v; rfl
  exact ⟨fit,by simpa only [same] using seen,by simpa only [same] using typed,row,rfl,rfl⟩

/-- The term for the length of a row. -/
theorem lengthVal {m : Term} {ka : Kind} {xs : List Value} (known : lengthTerm ty a = some m) (row : ka.row = true)
    (seen : Sees (a.val p ρ) (.node ka xs)) : m.val p ρ = .int xs.length := by
  have eq : m = .len a := by unfold lengthTerm at known; split at known <;> cases known <;> rfl
  have same : label ka = some .list := by cases ka <;> first | rfl | cases row
  obtain ⟨ds,eq',len,_⟩ := seesNode same seen
  rw [eq,Term.valLen,eq',Image.childrenNode,len]

/-- It has the variables of the term. -/
theorem lengthLow {m : Term} {n : Nat} (known : lengthTerm ty a = some m) (old : a.low n = true) : m.low n = true := by
  unfold lengthTerm at known; split at known <;> cases known <;> exact old

/-- A write to an element of a slice keeps the length. -/
theorem rebuiltLength {z : Proj} (made : rebuild p back σ (.Slice ty) a (z::q) b = some new) :
    (new.val p ρ).children.length = (a.val p ρ).children.length := by
  cases z <;> try (simp [rebuild] at made; done)
  case Index l =>
    simp only [rebuild,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨x,_,inner,_,rfl⟩ := made
    rw [Term.valSet,Image.childrenNode,replace]
    split <;> simp
  case Variant k =>
    cases q with
    | nil => simp [rebuild] at made
    | cons z q => cases z <;> simp [rebuild,partTypes] at made

#print axioms walked
#print axioms rebuilt
#print axioms holed
#print axioms placed
#print axioms placedRow
end Makoto.S1.Raw.Full.Goal
