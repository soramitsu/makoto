import DataStaticEdit

/-! What a static state says about a store, and why joins, new slot values,
    writes, drops and complete struct drops keep it true. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {f : Func} {st u a b : St} {s t : Store} {l root : Nat} {d : LocalDecl}
variable {v w x y z new : Value} {q h : Place} {pi rho path : List Nat} {k n : Nat} {ty : Ty}

/-- What the check of an index or a range recorded about an array of length `m`. -/
def Marks (s : Store) (l : Nat) (pi : List Nat) (m : Nat) : Proj → Prop
  | .Index d => ∃ i, s.nat d = some i ∧ Data.Ticket.mk l pi d m i ∈ s.tickets ∧ i < m
  | .Range lo hi => ∃ a b, s.nat lo = some a ∧ s.nat hi = some b ∧ Data.Ticket.mk l pi lo m a ∈ s.tickets ∧
      Data.Ticket.mk l pi hi m b ∈ s.tickets ∧ a ≤ b ∧ b ≤ m
  | _ => False

/-- The checked length is the length of the type. If the type has none, then
    it is the length of the array that is now at the place, if any. -/
def Long (s : Store) (q : Place) (n : Option Nat) (m : Nat) : Prop :=
  match n with
  | some k => m = k
  | none => ∀ v pi y, s.locals[q.localId]? = some v → Walk s q.localId [] v q.proj pi y →
      y.kind.row = true → y.children.length = m

structure Models (p : Program) (f : Func) (st : St) (s : Store) : Prop where
  size : s.locals.length = f.locals.length
  typed : ∀ (l : Nat) v d, s.locals[l]? = some v → f.locals[l]? = some d → Has p true d.ty v
  full : ∀ l v pi x, st.isWhole l = true → s.locals[l]? = some v → get pi v = some x → x.kind = .hole →
    ∃ h ∈ st.holes, h.1.localId = l ∧ ∃ rho y, Walk s l [] v h.1.proj rho y ∧ rho <+: pi
  none : ∀ l v, st.may l = false → s.locals[l]? = some v → v.owners = []
  clean : ∀ q v pi x, (q,true) ∈ st.holes → s.locals[q.localId]? = some v →
    Walk s q.localId [] v q.proj pi x → x.owners = []
  fact : ∀ q k, (q,k) ∈ st.facts → ∃ v pi x, s.locals[q.localId]? = some v ∧
    Walk s q.localId [] v q.proj pi x ∧ tagOf x = some k
  index : ∀ z q n, (z,q,n) ∈ st.index → ∃ pi m, route s q.proj = some pi ∧ Marks s q.localId pi m z ∧ Long s q n m

/-- `b` promises no more than `a` in any store. -/
def Sub (p : Program) (f : Func) (a b : St) : Prop := ∀ s, Models p f a s → Models p f b s

theorem Sub.refl : Sub p f a a := fun _ m => m
theorem Sub.trans {c : St} (x : Sub p f a b) (y : Sub p f b c) : Sub p f a c := fun s m => y s (x s m)

theorem zipWhole {xs ys : List Bool} (ok : ((List.zipWith (· && ·) xs ys)[l]?).getD false = true) :
    (xs[l]?).getD false = true ∧ (ys[l]?).getD false = true := by
  rw [List.getElem?_zipWith] at ok
  cases a : xs[l]? <;> cases b : ys[l]? <;> simp_all

theorem zipMay {xs ys : List Bool} (ok : ((List.zipWith (· || ·) xs ys)[l]?).getD true = false) :
    (xs[l]?).getD true = false ∧ (ys[l]?).getD true = false := by
  rw [List.getElem?_zipWith] at ok
  cases a : xs[l]? <;> cases b : ys[l]? <;> simp_all

theorem kept : (merge a b).holes = (((a.holes ++ b.holes).filter fun h => (merge a b).isWhole h.1.localId).map
    fun h => (h.1,h.2 && a.holes.contains (h.1,true) && b.holes.contains (h.1,true))).eraseDups := rfl

theorem sure (inside : (q,true) ∈ (merge a b).holes) : (q,true) ∈ a.holes ∧ (q,true) ∈ b.holes := by
  rw [kept,List.mem_eraseDups] at inside
  obtain ⟨h,_,eq⟩ := List.mem_map.mp inside
  simp only [Prod.mk.injEq,Bool.and_eq_true,List.contains_iff_mem] at eq
  obtain ⟨rfl,⟨_,one⟩,two⟩ := eq
  exact ⟨one,two⟩

theorem present {e : Place × Bool} (inside : e ∈ a.holes ∨ e ∈ b.holes)
    (whole : (merge a b).isWhole e.1.localId = true) : ∃ mark, (e.1,mark) ∈ (merge a b).holes := by
  refine ⟨e.2 && a.holes.contains (e.1,true) && b.holes.contains (e.1,true),?_⟩
  rw [kept,List.mem_eraseDups]
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_append.mpr inside,whole⟩,rfl⟩

/-- A store of either path has the joined state. -/
theorem mergeLeft : Sub p f a (merge a b) := fun s m => {
  size := m.size
  typed := m.typed
  full := fun l v pi x whole at' seen gap => by
    obtain ⟨h,inside,rfl,rho,y,go,le⟩ := m.full l v pi x (zipWhole whole).1 at' seen gap
    obtain ⟨mark,here⟩ := present (.inl inside) whole
    exact ⟨_,here,rfl,rho,y,go,le⟩
  none := fun l v may at' => m.none l v (zipMay may).1 at'
  clean := fun q v pi x inside => m.clean q v pi x (sure inside).1
  fact := fun q k inside => m.fact q k (List.mem_filter.mp inside).1
  index := fun d q n inside => m.index d q n (List.mem_filter.mp inside).1 }

theorem mergeRight : Sub p f b (merge a b) := fun s m => {
  size := m.size
  typed := m.typed
  full := fun l v pi x whole at' seen gap => by
    obtain ⟨h,inside,rfl,rho,y,go,le⟩ := m.full l v pi x (zipWhole whole).2 at' seen gap
    obtain ⟨mark,here⟩ := present (.inr inside) whole
    exact ⟨_,here,rfl,rho,y,go,le⟩
  none := fun l v may at' => m.none l v (zipMay may).2 at'
  clean := fun q v pi x inside => m.clean q v pi x (sure inside).2
  fact := fun q k inside => m.fact q k (by simpa using (List.mem_filter.mp inside).2)
  index := fun d q n inside => m.index d q n (by simpa using (List.mem_filter.mp inside).2) }

theorem folded {xs : List St} : Sub p f a (xs.foldl merge a) ∧ ∀ x ∈ xs, Sub p f x (xs.foldl merge a) := by
  induction xs generalizing a with
  | nil => exact ⟨.refl,by simp⟩
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := ih (a := merge a x)
    refine ⟨mergeLeft.trans one,fun y inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | later
    · exact mergeRight.trans one
    · exact rest y later

theorem met {xs : List St} {x : St} (inside : x ∈ xs) : ∃ y, meet xs = some y ∧ Sub p f x y := by
  cases xs with
  | nil => simp at inside
  | cons a xs =>
    refine ⟨_,rfl,?_⟩
    rcases List.mem_cons.mp inside with rfl | later
    · exact folded.1
    · exact folded.2 x later

/-! Changes of one slot. -/

theorem replaced (ok : s.replace l x = some t) : l < s.locals.length ∧
    t = {s with locals := s.locals.set l x, tickets := s.tickets.filter (·.dst != l)} := by
  simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,lt,rfl⟩ := ok
  exact ⟨lt,rfl⟩

theorem slotNe (ok : s.replace l x = some t) (ne : k ≠ l) : t.locals[k]? = s.locals[k]? := by
  obtain ⟨_,rfl⟩ := replaced ok
  simp [Ne.symm ne]

theorem slotEq (ok : s.replace l x = some t) : t.locals[l]? = some x := by
  obtain ⟨lt,rfl⟩ := replaced ok
  simp [lt]

theorem agreeing (ok : s.replace l x = some t) (ne : k ≠ l) : Agree s t k := by
  refine ⟨by simp [Store.nat,slotNe ok ne],fun r at' => ?_⟩
  obtain ⟨_,rfl⟩ := replaced ok
  subst at'
  simp [ne]

theorem agreeAll {q : List Proj} (ok : s.replace l x = some t) (none : mentions l q = false) :
    ∀ d, mentions d q = true → Agree s t d := fun d hit =>
  agreeing ok fun eq => by rw [eq,none] at hit; contradiction

theorem Agree.symm (h : Agree s t k) : Agree t s k := ⟨h.1.symm,fun r at' => (h.2 r at').symm⟩

theorem marked {i : Nat} {pi : List Nat} {z : Proj} (same : ∀ d, mentions d [z] = true → Agree s t d) (h : Marks s i pi k z) :
    Marks t i pi k z := by
  cases z <;> simp only [Marks] at h ⊢
  case Index d =>
    obtain ⟨a,val,ticket,lt⟩ := h
    have eq := same d (by simp [mentions])
    exact ⟨a,eq.1 ▸ val,(eq.2 _ rfl).mp ticket,lt⟩
  case Range lo hi =>
    obtain ⟨a,b,one,two,three,four,rest⟩ := h
    have eq := same lo (by simp [mentions])
    have eq' := same hi (by simp [mentions])
    exact ⟨a,b,eq.1 ▸ one,eq'.1 ▸ two,(eq.2 _ rfl).mp three,(eq'.2 _ rfl).mp four,rest⟩

theorem longer {n : Option Nat} (slot : t.locals[q.localId]? = s.locals[q.localId]?)
    (same : ∀ d, mentions d q.proj = true → Agree s t d) (h : Long s q n k) : Long t q n k := by
  cases n with
  | some => exact h
  | none => exact fun v pi y at' go => h v pi y (slot ▸ at') (carried go fun d hit => (same d hit).symm)

/-- A recorded check survives when its locals do not change and the array
    keeps its length. -/
theorem indexKept {z : Proj} {n : Option Nat} (m : Models p f st s) (ok : s.replace l x = some t)
    (inside : (z,q,n) ∈ st.index) (free : mentions l [z] = false) (free' : mentions l q.proj = false)
    (long : n = none → ∀ k, Long s q n k → Long t q n k) :
    ∃ pi k, route t q.proj = some pi ∧ Marks t q.localId pi k z ∧ Long t q n k := by
  obtain ⟨pi,k,at',marks,old⟩ := m.index z q n inside
  refine ⟨pi,k,?_,marked (agreeAll ok free) marks,?_⟩
  · rw [← rerouted fun d hit => (agreeAll ok free' d hit).1]; exact at'
  · cases n with
    | some => exact old
    | none => exact long rfl k old

theorem forgotten {e : Proj × Place × Option Nat} (inside : e ∈ (st.forget l).index) :
    e ∈ st.index ∧ mentions l [e.1] = false ∧ mentions l e.2.1.proj = false := by
  simpa [St.forget] using inside

theorem setUnfold {whole maybe : Bool} (ok : st.set l whole maybe = some u) :
    (∀ h ∈ st.holes, h.1.localId ≠ l → mentions l h.1.proj = false) ∧
    u.whole = st.whole.set l whole ∧ u.maybe = st.maybe.set l maybe ∧
    (∀ h, h ∈ u.holes ↔ h ∈ st.holes ∧ h.1.localId ≠ l) ∧
    (∀ e ∈ u.facts, e ∈ st.facts ∧ mentions l e.1.proj = false ∧ e.1.localId ≠ l) ∧
    (∀ e ∈ u.index, e ∈ st.index ∧ mentions l [e.1] = false ∧ mentions l e.2.1.proj = false ∧
      (e.2.2 = none → e.2.1.localId ≠ l)) := by
  simp only [St.set,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,pins,rfl⟩ := ok
  refine ⟨by simpa [Classical.or_iff_not_imp_left] using pins,rfl,rfl,fun h => by simp,fun e inside => ?_,
    fun e inside => ?_⟩
  · simpa [St.forget,and_assoc,and_comm,and_left_comm] using inside
  · obtain ⟨inside,far⟩ := List.mem_filter.mp inside
    obtain ⟨one,two,three⟩ := forgotten inside
    exact ⟨one,two,three,fun none => by simpa [none] using far⟩

theorem wholeSet {whole : Bool} (eq : u.whole = st.whole.set l whole) (ok : u.isWhole k = true) :
    if k = l then whole = true else st.isWhole k = true := by
  unfold St.isWhole at *
  rw [eq,List.getElem?_set] at ok
  split <;> rename_i same
  · subst same
    simp only [if_true] at ok
    split at ok <;> simp_all
  · simpa [Ne.symm same] using ok

theorem maySet {maybe : Bool} (eq : u.maybe = st.maybe.set l maybe) (ok : u.may k = false) :
    if k = l then maybe = false else st.may k = false := by
  unfold St.may at *
  rw [eq,List.getElem?_set] at ok
  split <;> rename_i same
  · subst same
    simp only [if_true] at ok
    split at ok <;> simp_all
  · simpa [Ne.symm same] using ok

/-- A new slot value needs its type. It must be complete to count as
    initialized, and free of boxes to count as empty. -/
theorem setModels {whole maybe : Bool} (m : Models p f st s) (ok : st.set l whole maybe = some u)
    (decl : f.locals[l]? = some d) (store : s.replace l x = some t) (good : Has p true d.ty x)
    (live : whole = true → x.live = true) (none : maybe = false → x.owners = []) : Models p f u t := by
  obtain ⟨pins,wh,mb,holes,facts,index⟩ := setUnfold ok
  constructor
  · obtain ⟨_,rfl⟩ := replaced store; simpa using m.size
  · intro k v e at' decl'
    by_cases same : k = l
    · subst same
      rw [slotEq store] at at'; cases at'
      rw [decl] at decl'; cases decl'
      exact good
    · rw [slotNe store same] at at'; exact m.typed k v e at' decl'
  · intro k v pi y full at' seen gap
    have full := wholeSet wh full
    split at full <;> rename_i same
    · subst same
      rw [slotEq store] at at'; cases at'
      exact absurd gap (liveGet (live full) seen)
    · rw [slotNe store same] at at'
      obtain ⟨h,inside,rfl,rho,z,go,le⟩ := m.full k v pi y full at' seen gap
      exact ⟨h,(holes h).mpr ⟨inside,same⟩,rfl,rho,z,carried go (agreeAll store (pins h inside same)),le⟩
  · intro k v empty at'
    have empty := maySet mb empty
    split at empty <;> rename_i same
    · subst same
      rw [slotEq store] at at'; cases at'
      exact none empty
    · rw [slotNe store same] at at'; exact m.none k v empty at'
  · intro q v pi y inside at' go
    obtain ⟨inside,ne⟩ := (holes _).mp inside
    rw [slotNe store ne] at at'
    exact m.clean q v pi y inside at' (carried go fun d hit => (agreeAll store (pins _ inside ne) d hit).symm)
  · intro q k inside
    obtain ⟨inside,free,ne⟩ := facts _ inside
    obtain ⟨v,pi,y,at',go,tag⟩ := m.fact q k inside
    exact ⟨v,pi,y,by rw [slotNe store ne]; exact at',carried go (agreeAll store free),tag⟩
  · intro z q n inside
    obtain ⟨inside,free,free',ne⟩ := index _ inside
    exact indexKept m store inside free free' fun none k =>
      longer (slotNe store (ne none)) (agreeAll store free')

/-- A local whose root is a dropped part becomes uninitialized. -/
theorem rootModels {mark : Bool} (m : Models p f st s) (inside : (⟨l,[]⟩,mark) ∈ st.holes)
    (ok : st.set l false (!mark) = some u) : Models p f u s := by
  obtain ⟨_,wh,mb,holes,facts,index⟩ := setUnfold ok
  constructor
  · exact m.size
  · exact m.typed
  · intro k v pi y full at' seen gap
    have full := wholeSet wh full
    split at full <;> try contradiction
    rename_i same
    obtain ⟨h,inside,rfl,rest⟩ := m.full k v pi y full at' seen gap
    exact ⟨h,(holes h).mpr ⟨inside,same⟩,rfl,rest⟩
  · intro k v empty at'
    have empty := maySet mb empty
    split at empty <;> rename_i same
    · subst same
      simp only [Bool.not_eq_eq_eq_not,Bool.not_false] at empty
      subst empty
      exact m.clean _ v [] v inside at' .here
    · exact m.none k v empty at'
  · exact fun q v pi y inside => m.clean q v pi y ((holes _).mp inside).1
  · exact fun q k inside => m.fact q k (facts _ inside).1
  · exact fun d q n inside => m.index d q n (index _ inside).1

/-! Writes inside a slot. -/

theorem tagSame (kind : y.kind = x.kind) (len : y.children.length = x.children.length) : tagOf y = tagOf x := by
  obtain ⟨k,xs⟩ := x
  obtain ⟨k',ys⟩ := y
  simp only [Value.kind,Value.children] at kind len
  subst kind
  cases k' <;> try rfl
  · cases xs <;> cases ys <;> simp_all [tagOf]
  · match xs,ys,len with
    | [],[],_ => rfl
    | [_],[_],_ => rfl
    | _::_::_,_::_::_,_ => rfl

/-- What the new state may claim after a write at `q`. -/
structure Rewrites (st u : St) (q : Place) (live bare : Prop) (n : Nat) : Prop where
  whole : u.whole = st.whole
  self : mentions q.localId q.proj = false
  pins : ∀ h ∈ st.holes, mentions q.localId h.1.proj = false
  keep : ∀ h ∈ st.holes, below q h.1 = false → ∃ mark, (h.1,mark) ∈ u.holes
  gaps : live ∨ ∃ mark, (q,mark) ∈ u.holes
  clean : ∀ h, (h,true) ∈ u.holes → (h = q ∧ bare) ∨ ((h,true) ∈ st.holes ∧ (bare ∨ apart h q = true))
  may : ∀ k, u.may k = false → st.may k = false ∧ (k = q.localId → bare)
  facts : ∀ e ∈ u.facts, e ∈ st.facts ∧ mentions q.localId e.1.proj = false ∧
    (e.1.localId = q.localId → covers q.proj e.1.proj = false)
  index : ∀ e ∈ u.index, e ∈ st.index ∧ mentions q.localId [e.1] = false ∧ mentions q.localId e.2.1.proj = false ∧
    (e.2.2 = none → e.2.1.localId = q.localId → covers q.proj e.2.1.proj = false ∨ deep e.2.1.proj < n)

theorem writeModels {W : List Nat → Prop} {live bare : Prop} (m : Models p f st s) (r : Rewrites st u q live bare n)
    (at' : s.locals[q.localId]? = some v) (c : Changed s q W live bare n v w)
    (store : s.replace q.localId w = some t) (decl : f.locals[q.localId]? = some d)
    (good : Has p true d.ty w) : Models p f u t := by
  -- A place that reaches a written path is covered by `q`.
  have hits : ∀ {e pi y}, Walk s q.localId [] v e pi y → ∀ rho, W rho → rho <+: pi → covers q.proj e = true ∧ n ≤ deep e := by
    intro e pi y walk rho inside le
    obtain ⟨big,r1,y1,front,le'⟩ := c.way rho inside
    exact ⟨overlap front walk (le'.trans le),by rw [← deepWalk walk]; exact Nat.le_trans big le.length_le⟩
  constructor
  · obtain ⟨_,rfl⟩ := replaced store; simpa using m.size
  · intro k v' e at'' decl'
    by_cases same : k = q.localId
    · subst same
      rw [slotEq store] at at''; cases at''
      rw [decl] at decl'; cases decl'
      exact good
    · rw [slotNe store same] at at''; exact m.typed k v' e at'' decl'
  · intro k v' pi y full at'' seen gap
    have full : st.isWhole k = true := by simpa [St.isWhole,r.whole] using full
    by_cases same : k = q.localId
    · subst same
      rw [slotEq store] at at''; cases at''
      by_cases under : Under W pi
      · rcases r.gaps with live | ⟨mark,inside⟩
        · exact absurd gap ((c.new pi y under seen).1 live)
        · obtain ⟨rho,written,le⟩ := under
          obtain ⟨_,r1,y1,front,le'⟩ := c.way rho written
          obtain ⟨y2,there⟩ := c.over front
          exact ⟨_,inside,rfl,r1,y2,carried there (agreeAll store r.self),le'.trans le⟩
      · obtain ⟨x',old,kind,_⟩ := alike (c.edit pi under).symm seen
        obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ v pi x' full at' old (kind ▸ gap)
        have outside : below q h.1 = false := by
          simp only [below,root,beq_self_eq_true,Bool.true_and,decide_eq_false_iff_not]
          rintro ⟨more,eq⟩
          rw [← eq] at walk
          obtain ⟨r1,r2,z1,rfl,front,_⟩ := divided c.fit walk
          exact (c.inner _ _ _ _ front ((List.prefix_append ..).trans le) under seen).1 gap
        obtain ⟨mark,inside'⟩ := r.keep h inside outside
        obtain ⟨z',walk'⟩ := crossed c.edit walk fun rho' inside le' =>
          absurd ⟨rho',inside,le'.trans le⟩ under
        exact ⟨_,inside',root,rho,z',carried walk' (agreeAll store (r.pins h inside)),le⟩
    · rw [slotNe store same] at at''
      obtain ⟨h,inside,rfl,rho,z,walk,le⟩ := m.full k v' pi y full at'' seen gap
      obtain ⟨mark,inside'⟩ := r.keep h inside (by simp [below,Ne.symm same])
      exact ⟨_,inside',rfl,rho,z,carried walk (agreeAll store (r.pins h inside)),le⟩
  · intro k v' empty at''
    obtain ⟨old,free⟩ := r.may k empty
    by_cases same : k = q.localId
    · subst same
      rw [slotEq store] at at''; cases at''
      refine barely _ fun pi z seen => ?_
      by_cases under : Under W pi
      · exact (c.new pi z under seen).2 (free rfl)
      · obtain ⟨x',old',kind,_⟩ := alike (c.edit pi under).symm seen
        rw [← kind]; exact bareGet (m.none _ v old at') old'
    · rw [slotNe store same] at at''; exact m.none k v' old at''
  · intro h v' pi y inside at'' walk
    rcases r.clean h inside with ⟨rfl,free⟩ | ⟨old,free⟩
    · rw [slotEq store] at at''; cases at''
      exact c.tidy free (carried walk fun d hit => (agreeAll store r.self d hit).symm)
    · have walk := carried walk fun d hit => (agreeAll store (r.pins _ old) d hit).symm
      by_cases same : h.localId = q.localId
      · rw [same,slotEq store] at at''; cases at''
        rw [same] at walk
        -- A written path below or above the dropped part contradicts `apart`.
        have clear : ¬bare → ∀ rho, W rho → ¬ rho <+: pi ∧ ¬ pi <+: rho := by
          intro no rho written
          have far := free.resolve_left no
          simp only [apart,same,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
            Bool.not_eq_eq_eq_not,Bool.not_true] at far
          obtain ⟨_,r1,y1,front,le'⟩ := c.way rho written
          obtain ⟨y2,front⟩ := c.over front
          refine ⟨fun le => ?_,fun le => ?_⟩
          · rw [overlap front walk (le'.trans le)] at far; exact absurd far.2 (by simp)
          · rcases List.prefix_or_prefix_of_prefix le le' with a | b
            · rw [overlap walk front a] at far; exact absurd far.1 (by simp)
            · rw [overlap front walk b] at far; exact absurd far.2 (by simp)
        by_cases above : ∃ rho, W rho ∧ rho <+: pi ∧ rho ≠ pi
        · obtain ⟨rho,written,le,_⟩ := above
          have free : bare := Classical.byContradiction fun no => (clear no rho written).1 le
          refine barely _ fun sigma z seen => ?_
          have whole : get (pi ++ sigma) w = some z := by rw [getAppend,reads walk]; exact seen
          exact (c.new _ _ ⟨rho,written,le.trans (List.prefix_append ..)⟩ whole).2 free
        · obtain ⟨y0,walk'⟩ := crossed c.edit.symm walk fun rho written le =>
            Classical.byContradiction fun ne => above ⟨rho,written,le,ne⟩
          have none := m.clean h v pi y0 old (by rw [same]; exact at') (by rw [same]; exact walk')
          refine barely _ fun sigma z seen => ?_
          have whole : get (pi ++ sigma) w = some z := by rw [getAppend,reads walk]; exact seen
          by_cases under : Under W (pi ++ sigma)
          · refine (c.new _ _ under whole).2 (Classical.byContradiction fun no => ?_)
            obtain ⟨rho,written,le⟩ := under
            rcases List.prefix_or_prefix_of_prefix le (List.prefix_append pi sigma) with a | b
            · exact (clear no rho written).1 a
            · exact (clear no rho written).2 b
          · obtain ⟨x',old',kind,_⟩ := alike (c.edit _ under).symm whole
            rw [getAppend,reads walk',Option.bind_some] at old'
            rw [← kind]; exact bareGet none old'
      · rw [slotNe store same] at at''
        exact m.clean h v' pi y old at'' walk
  · intro e k inside
    obtain ⟨old,free,far⟩ := r.facts _ inside
    obtain ⟨v',pi,y,at'',walk,tag⟩ := m.fact e k old
    by_cases same : e.localId = q.localId
    · have far := far same
      rw [same,at'] at at''; cases at''
      rw [same] at walk
      have out : ¬Under W pi := fun ⟨rho,written,le⟩ => by rw [(hits walk rho written le).1] at far; contradiction
      obtain ⟨z,walk'⟩ := crossed c.edit walk fun rho written le => absurd ⟨rho,written,le⟩ out
      obtain ⟨z',seen,kind,len⟩ := alike (c.edit pi out) (reads walk)
      rw [reads walk'] at seen; cases seen
      refine ⟨w,pi,z,by rw [same]; exact slotEq store,?_,by rw [tagSame kind len]; exact tag⟩
      rw [same]
      exact carried walk' (agreeAll store free)
    · exact ⟨v',pi,y,by rw [slotNe store same]; exact at'',carried walk (agreeAll store free),tag⟩
  · intro z e n' inside
    obtain ⟨old,free,free',far⟩ := r.index _ inside
    refine indexKept m store old free free' fun none k long => ?_
    simp only at none
    subst none
    by_cases same : e.localId = q.localId
    · intro v' pi y at'' walk isRow
      have walk := carried walk fun d hit => (agreeAll store free' d hit).symm
      rw [same,slotEq store] at at''; cases at''
      rw [same] at walk
      have out : ¬Under W pi := fun ⟨rho,written,le⟩ => by
        obtain ⟨big,r1,y1,front,le'⟩ := c.way rho written
        obtain ⟨y2,front⟩ := c.over front
        rcases far rfl same with far | small
        · rw [overlap front walk (le'.trans le)] at far; contradiction
        · have small : deep e.proj < n := small
          have := le.length_le
          rw [deepWalk walk] at this
          omega
      obtain ⟨y0,walk'⟩ := crossed c.edit.symm walk fun rho written le => absurd ⟨rho,written,le⟩ out
      obtain ⟨y1,seen,kind,len⟩ := alike (c.edit pi out).symm (reads walk)
      rw [reads walk'] at seen; cases seen
      rw [← len]
      exact long v pi y0 (by rw [same]; exact at') (by rw [same]; exact walk') (kind ▸ isRow)
    · exact longer (slotNe store same) (agreeAll store free') long

variable {flag elems : Bool}

theorem clobbered {e : Place × Nat} (inside : e ∈ (st.clobber q elems).facts) : e ∈ st.facts ∧
    mentions q.localId e.1.proj = false ∧ (e.1.localId = q.localId → covers q.proj e.1.proj = false) := by
  simp only [St.clobber,St.forget,List.mem_filter,Bool.not_eq_eq_eq_not,Bool.not_true,
    Bool.or_eq_true,bne_iff_ne] at inside
  exact ⟨inside.1.1,inside.1.2,fun same => inside.2.resolve_left (absurd same)⟩

theorem unmeasured {e : Proj × Place × Option Nat} (inside : e ∈ (st.clobber q elems).index) :
    e ∈ st.index ∧ mentions q.localId [e.1] = false ∧ mentions q.localId e.2.1.proj = false ∧
      (e.2.2 = none → e.2.1.localId = q.localId → covers q.proj e.2.1.proj = false ∨ deep e.2.1.proj < depth q elems) := by
  obtain ⟨inside,far⟩ := List.mem_filter.mp inside
  obtain ⟨one,two,three⟩ := forgotten inside
  exact ⟨one,two,three,fun none same => by simpa [none,same] using far⟩

theorem filled' {live bare : Prop} (ok : st.fill q flag elems = some u) (full : live)
    (free : flag = true → bare) : Rewrites st u q live bare (depth q elems) := by
  simp only [St.fill,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,List.all_eq_true] at ok
  obtain ⟨_,⟨self,pins⟩,rfl⟩ := ok
  refine ⟨rfl,self,pins,fun h inside out => ?_,.inl full,fun h inside => ?_,fun k may => ?_,
    fun e inside => clobbered (elems := elems) inside,fun e inside => unmeasured inside⟩
  · exact ⟨h.2 && (flag || apart h.1 q),List.mem_map.mpr
      ⟨h,List.mem_filter.mpr ⟨inside,by simp [out]⟩,rfl⟩⟩
  · obtain ⟨g,old,eq⟩ := List.mem_map.mp inside
    simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.or_eq_true] at eq
    obtain ⟨rfl,mark,far⟩ := eq
    exact .inr ⟨by rw [← mark]; exact (List.mem_filter.mp old).1,far.imp free id⟩
  · have := maySet rfl may
    split at this <;> rename_i same
    · subst same
      simp only [Bool.or_eq_false_iff,Bool.not_eq_eq_eq_not,Bool.not_false] at this
      exact ⟨this.1,fun _ => free this.2⟩
    · exact ⟨this,fun eq => absurd eq same⟩

theorem emptied {live bare : Prop} (ok : st.gap q elems flag = some u) (free : flag = true → bare) :
    Rewrites st u q live bare (depth q elems) := by
  simp only [St.gap,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,List.all_eq_true] at ok
  obtain ⟨_,⟨self,pins⟩,rfl⟩ := ok
  refine ⟨rfl,self,pins,fun h inside out => ?_,.inr ⟨flag,by simp⟩,fun h inside => ?_,
    fun k may => ?_,fun e inside => clobbered (elems := elems) inside,fun e inside => unmeasured inside⟩
  · exact ⟨h.2 && (flag || apart h.1 q),List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨h,List.mem_filter.mpr ⟨inside,by simp [out]⟩,rfl⟩))⟩
  · rcases List.mem_append.mp inside with old | here
    · obtain ⟨g,was,eq⟩ := List.mem_map.mp old
      simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.or_eq_true] at eq
      obtain ⟨rfl,mark,far⟩ := eq
      exact .inr ⟨by rw [← mark]; exact (List.mem_filter.mp was).1,far.imp free id⟩
    · simp only [List.mem_singleton,Prod.mk.injEq] at here
      exact .inl ⟨here.1,free here.2.symm⟩
  · have := maySet rfl may
    split at this <;> rename_i same
    · subst same
      simp only [Bool.or_eq_false_iff,Bool.not_eq_eq_eq_not,Bool.not_false] at this
      exact ⟨this.1,fun _ => free this.2⟩
    · exact ⟨this,fun eq => absurd eq same⟩

/-! Checked places. -/

theorem deepPos {a : List Proj} (ok : aligned a = true) (more : a ≠ []) : 0 < deep a := by
  fun_cases aligned a <;> simp_all [deep,aligned]

theorem coversMore {a b c : List Proj} (ok : aligned b = true) (hit : covers a b = true) :
    covers a (b ++ c) = true := by
  fun_induction covers a b
  case case10 a b none one no1 no2 no3 no4 no5 no6 no7 =>
    rcases a with _ | ⟨x,xs⟩
    · exact (none rfl).elim
    rcases b with _ | ⟨y,ys⟩
    · exact (one _ _ rfl rfl).elim
    cases x <;> cases y <;> try (simp [covers]; done)
    case Field.Field => exact (no2 _ _ _ _ rfl rfl).elim
    case Index.Index => exact (no3 _ _ _ _ rfl rfl).elim
    case Index.Range => exact (no4 _ _ _ _ _ rfl rfl).elim
    case Range.Index => exact (no5 _ _ _ _ _ rfl rfl).elim
    case Range.Range => exact (no6 _ _ _ _ _ _ rfl rfl).elim
    case Deref.Deref => exact (no7 _ _ rfl rfl).elim
    case Variant.Variant =>
      rcases ys with _ | ⟨y,ys⟩
      · simp [aligned] at ok
      cases y <;> simp [aligned] at ok
      rcases xs with _ | ⟨x,xs⟩
      · rfl
      cases x <;> try rfl
      exact (no1 _ _ _ _ _ _ rfl rfl).elim
  all_goals simp_all [covers,aligned]

variable {ok : List Proj → Proj → Option Nat → Bool} {pre : List Proj}

theorem followShape {q : List Proj} {t : Ty} (types : follow p ok pre ty q = some t) :
    aligned q = true ∧ solo q = true := by
  fun_induction follow p ok pre ty q
  case case1 => exact ⟨rfl,rfl⟩
  case case3 ih => simpa [solo,aligned] using ih types
  case case4 | case7 => contradiction
  all_goals
    rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    simp only [solo,aligned,List.all_cons,Bool.true_and]
  case case2 => obtain ⟨_,_,_,_,types⟩ := types; exact ih _ types
  case case5 => obtain ⟨_,_,_,_,types⟩ := types; exact ih _ types
  case case6 => obtain ⟨_,_,_,_,_,_,types⟩ := types; exact ih _ types

/-- A recorded check is about the array that is at the place now. -/
theorem recalled {z : Proj} {n : Option Nat} (m : Models p f st s) (inside : (z,q,n) ∈ st.index)
    (at' : s.locals[q.localId]? = some v) (go : Walk s q.localId [] v q.proj pi y) (one : solo q.proj = true)
    (isRow : y.kind.row = true) (len : ∀ k, n = some k → y.children.length = k) :
    Marks s q.localId pi y.children.length z := by
  obtain ⟨rho,k,way,marks,long⟩ := m.index _ _ n inside
  have same : rho = pi := by simpa [routed go one] using way.symm
  subst same
  have size : y.children.length = k := by
    cases n with
    | some n => rw [len n rfl]; exact long.symm
    | none => exact long v rho y at' go isRow
  rw [size]
  exact marks

/-- What the static checks of a place mean in a store of this state. -/
theorem known (m : Models p f st s) (at' : s.locals[q.localId]? = some v) (safe : st.reaches q = true)
    (good : aligned q.proj = true) (one : solo q.proj = true) :
    Known s q.localId (st.proves q.localId) [] [] v q.proj := by
  simp only [St.reaches,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,
    Bool.not_eq_eq_eq_not,Bool.not_true,Bool.and_eq_false_iff,decide_eq_false_iff_not] at safe
  constructor
  · intro a b pi y eq more go gap
    obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ v pi y safe.1 at' (reads go) gap
    have hit := overlap walk go le
    have fine := alignedWalk go
    rw [eq,alignedAppend fine] at good
    have shorter := deepPos good more
    have len := le.length_le
    rw [deepWalk walk,deepWalk go] at len
    rcases safe.2 h inside with far | far | far
    · exact far root
    · rw [eq,coversMore fine hit] at far; contradiction
    · rw [eq,deepAppend] at far; omega
  · intro a b d n pi y eq found go isRow len
    simp only [St.proves,List.nil_append,List.contains_iff_mem] at found
    have front : solo a = true := by
      rw [eq,singleAppend,Bool.and_eq_true] at one; exact one.1
    obtain ⟨i,val,ticket,lt⟩ := recalled m found at' go front isRow len
    exact ⟨i,val,by simpa using ticket,lt⟩
  · intro a b k pi y eq found go
    simp only [St.proves,List.nil_append,List.contains_iff_mem] at found
    obtain ⟨v',rho,z,here,walk,tag⟩ := m.fact _ k found
    have here : s.locals[q.localId]? = some v' := here
    rw [at'] at here; cases here
    rw [(sameWalk go walk (by rw [eq,singleAppend,Bool.and_eq_true] at one; exact one.1)).2]
    exact tag

/-- A place that no dropped part contains resolves to a value of its type. -/
theorem located (m : Models p f st s) (types : place p f st q = some ty) (safe : st.reaches q = true) :
    ∃ v d pi x, s.locals[q.localId]? = some v ∧ f.locals[q.localId]? = some d ∧
      Walk s q.localId [] v q.proj pi x ∧ locate s q = some (v,pi,x) ∧ Has p true d.ty v ∧ Has p true ty x ∧
      ∀ new w, Has p true ty new → patch pi v new = some w → Has p true d.ty w := by
  simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
  obtain ⟨d,decl,types⟩ := types
  have lt : q.localId < s.locals.length := by
    rw [m.size]; exact (List.getElem?_eq_some_iff.mp decl).choose
  have at' := List.getElem?_eq_getElem lt
  have typed := m.typed _ _ d at' decl
  have shape := followShape types
  obtain ⟨pi,x,go⟩ := finds types typed (known m at' safe shape.1 shape.2)
  obtain ⟨good,back⟩ := lands go typed types
  refine ⟨_,d,pi,x,at',decl,go,?_,typed,good,back⟩
  simp [locate,at',resolves go shape.2,reads go]

theorem readyReaches (safe : st.ready q = true) : st.reaches q = true := by
  simp only [St.ready,St.reaches,Bool.and_eq_true,List.all_eq_true] at safe ⊢
  refine ⟨safe.1,fun h inside => ?_⟩
  have := safe.2 h inside
  simp only [apart,Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at this ⊢
  exact this.imp id fun far => by simp [far.1]

/-- A place that no dropped part overlaps holds a complete value. -/
theorem complete' (m : Models p f st s) (types : place p f st q = some ty) (safe : st.ready q = true) :
    ∃ v d pi x, s.locals[q.localId]? = some v ∧ f.locals[q.localId]? = some d ∧
      Walk s q.localId [] v q.proj pi x ∧ locate s q = some (v,pi,x) ∧ Has p true d.ty v ∧ Has p false ty x ∧
      ∀ new w, Has p true ty new → patch pi v new = some w → Has p true d.ty w := by
  obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := located m types (readyReaches safe)
  refine ⟨v,d,pi,x,at',decl,go,found,typed,complete good (solid x fun sigma y seen gap => ?_),back⟩
  simp only [St.ready,Bool.and_eq_true,List.all_eq_true] at safe
  have whole : get (pi ++ sigma) v = some y := by rw [getAppend,reads go]; exact seen
  obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ v _ y safe.1 at' whole gap
  have far := safe.2 h inside
  simp only [apart,root,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_eq_eq_not,
    Bool.not_true] at far
  rcases List.prefix_or_prefix_of_prefix le (List.prefix_append pi sigma) with a | b
  · rw [overlap walk go a] at far; exact absurd far.1 (by simp)
  · rw [overlap go walk b] at far; exact absurd far.2 (by simp)

/-! Accesses to elements. -/

theorem numberRange {h : Bool} {n : Int} {it : IntTy} (ok : Has p h ty v) (eq : v = .node (.number n it) []) :
    Data.inRange it n = true := by
  induction ok with
  | number ok => cases eq; exact ok
  | refined _ _ ih => exact ih eq
  | _ => cases eq

theorem natSmall {i : Nat} (m : Models p f st s) (val : s.nat k = some i) : i < 2^64 := by
  simp only [Store.nat,Option.bind_eq_bind,Option.bind_eq_some_iff] at val
  obtain ⟨v,at',val⟩ := val
  split at val <;> try contradiction
  rename_i n
  have lt : k < f.locals.length := by rw [← m.size]; exact (List.getElem?_eq_some_iff.mp at').choose
  have good := numberRange (m.typed k _ _ at' (List.getElem?_eq_getElem lt)) rfl
  simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq] at good
  simp only [Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq] at val
  obtain ⟨_,_,rfl⟩ := val
  omega

/-- What an access to the elements of a checked place of type `b` finds. `e` is
    their type, and `n` is their number if the type of the place has it. -/
structure Found (p : Program) (f : Func) (s : Store) (q : Place) (b e : Ty) (n : Option Nat) (d : LocalDecl) (w : Row) : Prop where
  found : rowAt s q = some w
  decl : f.locals[q.localId]? = some d
  size : ∀ k, n = some k → w.hi - w.lo = k
  small : n = none → w.hi - w.lo < 2^64
  bare : solo q.proj = true → plain p b = true → w.kind.owns = []
  inner : ∀ x ∈ w.elems, Has p true e x
  back : ∀ ys z, ys.length = w.hi - w.lo → (∀ y ∈ ys, Has p true e y) → w.fill ys = some z → Has p true d.ty z

theorem rowKind {k : Kind} {xs : List Value} (isRow : k.row = true) : (Value.node k xs).kind ≠ .hole := by
  rintro rfl; simp [Kind.row] at isRow

theorem refilled {w : Row} {e b : Ty} {n : Option Nat} (known : row p b = some (e,n)) (isRow : w.kind.row = true)
    (typed : Has p true b (.node w.kind w.elems)) (low : w.lo ≤ w.hi) (high : w.hi ≤ w.elems.length)
    (back : ∀ new z, Has p true b new → patch w.path w.root new = some z → Has p true ty z) :
    ∀ ys z, ys.length = w.hi - w.lo → (∀ y ∈ ys, Has p true e y) → w.fill ys = some z → Has p true ty z := by
  intro ys z len all write
  obtain ⟨_,_,eq,_,_,_,_,old,again⟩ := ofRow known typed (rowKind isRow)
  cases eq
  refine back _ z (again true _ (spliceLength len low high) fun x inside => ?_) write
  exact (spliceMem inside).elim (old x) (all x)

/-- Elements of a checked place are found if no dropped part contains them
    and, for a whole array, if the place itself is not empty. -/
theorem windowed {e : Ty} {n : Option Nat} (m : Models p f st s) (types : spot p f st q = some ty)
    (elem : row p ty = some (e,n)) (safe : st.reaches q = true)
    (full : solo q.proj = true → ∀ v pi y, s.locals[q.localId]? = some v → Walk s q.localId [] v q.proj pi y → y.kind ≠ .hole) :
    ∃ d w, Found p f s q ty e n d w := by
  unfold spot at types
  split at types
  · obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := located m types safe
    have one := locatedSingle found
    obtain ⟨k,xs,rfl,isRow,owns,size,small,all,_⟩ := ofRow elem good (full one v pi x at' go)
    exact ⟨d,_,fullRow found isRow,decl,by simpa using size,by simpa using small,fun _ => owns,all,
      refilled elem isRow good (Nat.zero_le _) (Nat.le_refl _) back⟩
  · rename_i base lo hi eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at types
    obtain ⟨bt,front,t,n',shape,_,proof,rfl⟩ := types
    have whole := cutEq eq
    simp only [St.reaches,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,
      Bool.not_eq_eq_eq_not,Bool.not_true,Bool.and_eq_false_iff,decide_eq_false_iff_not] at safe
    have fine : aligned base = true := by
      simp only [place,Option.bind_eq_bind,Option.bind_eq_some_iff] at front
      obtain ⟨_,_,front⟩ := front
      exact (followShape front).1
    have clear : ∀ h ∈ st.holes, h.1.localId = q.localId → covers h.1.proj base = true → ¬ deep h.1.proj ≤ deep base := by
      intro h inside root hit le
      rcases safe.2 h inside with far | far | far
      · exact far root
      · rw [whole,coversMore fine hit] at far; contradiction
      · rw [whole,deepAppend] at far; simp only [deep] at far; omega
    obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := located (q := ⟨q.localId,base⟩) m front (by
      simp only [St.reaches,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,
        Bool.not_eq_eq_eq_not,Bool.not_true,Bool.and_eq_false_iff,decide_eq_false_iff_not]
      refine ⟨safe.1,fun h inside => ?_⟩
      by_cases root : h.1.localId = q.localId
      · by_cases hit : covers h.1.proj base = true
        · exact .inr (.inr fun lt => clear h inside root hit (Nat.le_of_lt lt))
        · exact .inr (.inl (by simpa using hit))
      · exact .inl root)
    have one := locatedSingle found
    obtain ⟨k,xs,rfl,isRow,_,size,small,all,_⟩ := ofRow shape good (fun gap => by
      obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ v pi x safe.1 at' (reads go) gap
      refine clear h inside root (overlap walk go le) ?_
      rw [← deepWalk walk,← deepWalk go]; exact le.length_le)
    simp only [St.proves,List.contains_iff_mem] at proof
    obtain ⟨a,b,first,second,t1,t2,low,high⟩ := recalled m proof at' go one isRow size
    have elem : t = e ∧ none = n := by simpa [row,strip] using elem
    obtain ⟨rfl,rfl⟩ := elem
    have got : rowAt s q = some ⟨v,pi,k,xs,a,b⟩ := by
      simp only [rowAt,eq,found,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,allowed,Option.some.injEq]
      exact ⟨_,rfl,(),isRow,a,first,b,second,(),⟨t1,t2,low,high⟩,rfl⟩
    exact ⟨d,_,got,decl,by simp,fun _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (natSmall m second),fun one => absurd one (by rw [cutSingle eq]; simp),all,
      refilled shape isRow good low high back⟩

theorem readyFull (m : Models p f st s) (safe : st.ready q = true) (at' : s.locals[q.localId]? = some v)
    (go : Walk s q.localId [] v q.proj pi y) : y.kind ≠ .hole := by
  intro gap
  simp only [St.ready,Bool.and_eq_true,List.all_eq_true] at safe
  obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ v pi y safe.1 at' (reads go) gap
  have far := safe.2 h inside
  simp only [apart,root,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_eq_eq_not,
    Bool.not_true] at far
  rw [overlap walk go le] at far; exact absurd far.1 (by simp)

/-- If no dropped part overlaps the elements, then they are complete. -/
theorem intactRow {w : Row} (m : Models p f st s) (found : rowAt s q = some w) (safe : st.ready q = true) :
    ∀ x ∈ (w.elems.take w.hi).drop w.lo, x.live = true := by
  intro x inside
  obtain ⟨j,at''⟩ := List.mem_iff_getElem?.mp inside
  rw [List.getElem?_drop,List.getElem?_take] at at''
  split at at'' <;> try contradiction
  rename_i low
  have sp := spans found
  obtain ⟨slot,_⟩ := rowed found
  refine solid x fun sigma y seen gap => ?_
  simp only [St.ready,Bool.and_eq_true,List.all_eq_true] at safe
  have whole : get ((w.path ++ [w.lo+j]) ++ sigma) w.root = some y := by
    rw [List.append_assoc,getAppend,sp.node,Option.bind_some]
    simpa [get,at''] using seen
  obtain ⟨h,inside,root,rho,z,walk,le⟩ := m.full _ _ _ y safe.1 slot whole gap
  obtain ⟨r,y',go,le'⟩ := sp.reach (w.lo+j) (by omega) low
  have far := safe.2 h inside
  simp only [apart,root,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_eq_eq_not,
    Bool.not_true] at far
  rcases List.prefix_or_prefix_of_prefix le (le'.trans (List.prefix_append _ sigma)) with a | b
  · rw [overlap walk go a] at far; exact absurd far.1 (by simp)
  · rw [overlap go walk b] at far; exact absurd far.2 (by simp)

/-! Complete struct drops. -/

theorem mapped {α β : Type} {g : α → Option β} {xs : List α} {ys : List β} (ok : xs.mapM g = some ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, g x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨y,one,zs,rest,rfl⟩ := ok
    intro z inside
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨y,by simp,one⟩
    · obtain ⟨w,at',eq⟩ := ih rest z later
      exact ⟨w,by simp [at'],eq⟩

theorem surrounded {up : Place} {mark : Bool} (m : Models p f st s)
    (ok : surround p f st h = some (up,mark)) :
    aligned up.proj = true ∧ (mark = true → ∀ v pi x, s.locals[up.localId]? = some v →
      Walk s up.localId [] v up.proj pi x → x.owners = []) := by
  unfold surround at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨last,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨_,good,d,decl,ty,types,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i i shape
  split at ok <;> try contradiction
  rename_i sd found
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨marks,seen,rfl,eq⟩ := ok
  refine ⟨good,fun yes v pi x at' go => ?_⟩
  subst eq
  simp only [Bool.and_eq_true,List.all_eq_true,id_eq] at yes
  have view := (stripHas (n := 64)).mpr (lands go (m.typed _ v d at' decl) types).1
  rw [shape] at view
  cases view with
  | gap => exact noHole
  | record there len all =>
    rename_i xs
    rw [found] at there; cases there
    refine ownersNil.mpr ⟨rfl,fun c inside => ?_⟩
    obtain ⟨j,child⟩ := List.mem_iff_getElem?.mp inside
    have lt : j < sd.fields.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp child).choose
    obtain ⟨b,member,eq⟩ := mapped seen j (by simpa using lt)
    simp only [Option.map_eq_some_iff] at eq
    obtain ⟨g,hit,rfl⟩ := eq
    have here := List.mem_of_find?_eq_some hit
    have name := List.find?_some hit
    simp only [decide_eq_true_eq] at name
    have true' := yes.2 _ member
    refine m.clean ⟨h.localId,h.proj.dropLast ++ [.Field j]⟩ v (pi ++ [j]) c ?_ at' ?_
    · rw [← name,← true']; exact here
    · exact joined go (.step (q := [.Field j]) (r := []) rfl child .here)

theorem collapseModels {fuel : Nat} (m : Models p f st s) (ok : collapse p f l fuel st = some u) :
    Models p f u s := by
  induction fuel generalizing st with
  | zero => cases ok; exact m
  | succ n ih =>
    unfold collapse at ok
    split at ok
    · rename_i h hit
      have here := List.mem_of_find?_eq_some hit
      have name := List.find?_some hit
      simp only [decide_eq_true_eq] at name
      obtain ⟨q,mark⟩ := h
      simp only at name; subst name
      exact rootModels m here ok
    · split at ok
      · cases ok; exact m
      · rename_i up mark hit
        obtain ⟨h,_,hit⟩ := List.exists_of_findSome?_eq_some hit
        obtain ⟨good,clean⟩ := surrounded m hit
        refine ih ?_ ok
        refine ⟨m.size,m.typed,?_,m.none,?_,m.fact,m.index⟩
        · intro k v pi x whole at' seen gap
          obtain ⟨g,inside,rfl,rho,y,go,le⟩ := m.full k v pi x whole at' seen gap
          by_cases under : below up g.1 = true
          · simp only [below,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at under
            obtain ⟨same,rest,eq⟩ := under
            rw [← eq] at go
            obtain ⟨r1,r2,z,rfl,one,_⟩ := divided good go
            exact ⟨(up,mark),by simp,same,r1,z,one,(List.prefix_append ..).trans le⟩
          · exact ⟨g,by simp [inside,under],rfl,rho,y,go,le⟩
        · intro q v pi x inside at' go
          simp only [List.mem_append,List.mem_filter,List.mem_singleton,Prod.mk.injEq] at inside
          rcases inside with old | ⟨rfl,yes⟩
          · exact m.clean q v pi x old.1 at' go
          · exact clean yes.symm v pi x at' go

#print axioms mergeLeft
#print axioms mergeRight
#print axioms setModels
#print axioms writeModels
#print axioms located
#print axioms complete'
#print axioms collapseModels
end Makoto.S1.Raw.Full.Static
