import DataStaticCheck

/-! What a write changes. `W` holds the paths that receive new values. Every
    node that is not at or below such a path keeps its kind and its number of
    children. A write of one node and a write of neighbouring elements of an
    array are the two cases. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s t : Store} {root i n lo hi : Nat} {k : Kind} {q r : List Proj} {l : Place}
variable {acc pi rho sigma path : List Nat} {v w x y z new : Value} {xs ys : List Value}
variable {W : List Nat → Prop} {live bare : Prop}

/-- Kind and number of children of the node at a path. -/
def look (pi : List Nat) (v : Value) : Option (Kind × Nat) :=
  (get pi v).map fun x => (x.kind,x.children.length)

def Under (W : List Nat → Prop) (pi : List Nat) : Prop := ∃ rho, W rho ∧ rho <+: pi

def Edit (W : List Nat → Prop) (v w : Value) : Prop := ∀ pi, ¬Under W pi → look pi v = look pi w

theorem Edit.symm (e : Edit W v w) : Edit W w v := fun pi no => (e pi no).symm

theorem alike (same : look pi v = look pi w) (seen : get pi v = some x) :
    ∃ y, get pi w = some y ∧ y.kind = x.kind ∧ y.children.length = x.children.length := by
  simp only [look,seen,Option.map_some] at same
  obtain ⟨y,eq,rest⟩ := Option.map_eq_some_iff.mp same.symm
  simp only [Prod.mk.injEq] at rest
  exact ⟨y,eq,rest⟩

/-- A place leads to the same path if nothing above that path was written. -/
theorem crossed (edit : Edit W v w) (go : Walk s root acc v q pi x)
    (out : ∀ rho, W rho → rho <+: pi → rho = pi) : ∃ y, Walk s root acc w q pi y := by
  induction go generalizing W w with
  | here => exact ⟨w,.here⟩
  | @step acc k xs q i c r pi x opens child rest ih =>
    have top : ¬Under W [] := fun ⟨rho,inside,le⟩ => by
      have := List.prefix_nil.mp le
      subst this
      simpa using out [] inside (List.nil_prefix)
    obtain ⟨y,here,kind,len⟩ := alike (edit [] top) (x := .node k xs) rfl
    cases here
    obtain ⟨k',ys⟩ := w
    simp only [Value.kind,Value.children] at kind len
    subst kind
    have lt : i < ys.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp child).choose
    have child' := List.getElem?_eq_getElem lt
    obtain ⟨y,go⟩ := ih (W := fun r => W (i::r)) (w := ys[i]) (fun pi no => by
        have := edit (i::pi) fun ⟨rho,inside,le⟩ => by
          cases rho with
          | nil => exact top ⟨[],inside,List.nil_prefix⟩
          | cons j rho =>
            obtain ⟨rfl,le'⟩ := List.cons_prefix_cons.mp le
            exact no ⟨rho,inside,le'⟩
        simpa [look,get,child,child'] using this)
      fun rho inside le => by
        simpa using out (i::rho) inside (List.cons_prefix_cons.mpr ⟨rfl,le⟩)
    exact ⟨y,.step (len ▸ opens) child' go⟩

theorem barely : ∀ v : Value, (∀ pi x, get pi v = some x → x.kind.owns = []) → v.owners = []
  | .node k xs,all => ownersNil.mpr ⟨all [] _ rfl,fun x inside => barely x fun pi y seen => by
      obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp inside
      exact all (i::pi) y (by simpa [get,here] using seen)⟩

theorem bareGet (none : v.owners = []) (seen : get pi v = some x) : x.kind.owns = [] := by
  have := getOwners none seen
  obtain ⟨k,xs⟩ := x
  exact (ownersNil.mp this).1

theorem patchLook (write : patch path v new = some w) (out : ¬ path <+: pi) : look pi v = look pi w := by
  induction path generalizing v w pi with
  | nil => exact absurd List.nil_prefix out
  | cons i path ih =>
    obtain ⟨k,xs⟩ := v
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at write
    obtain ⟨c,child,z,deeper,rfl⟩ := write
    have valid := (List.getElem?_eq_some_iff.mp child).choose
    cases pi with
    | nil => simp [look,get,Value.kind,Value.children]
    | cons j pi =>
      by_cases same : i = j
      · subst same
        have := ih deeper (pi := pi) (by simpa [List.cons_prefix_cons] using out)
        simp only [look,get,child,List.getElem?_set,valid,if_true,Option.bind_eq_bind,Option.bind_some]
        exact this
      · simp [look,get,same]

/-! Neighbouring elements. -/

/-- The elements from `lo` up to `hi` become `ys`. -/
def splice (xs : List Value) (lo hi : Nat) (ys : List Value) : List Value := xs.take lo ++ ys ++ xs.drop hi

theorem spliceLength (len : ys.length = hi - lo) (le : lo ≤ hi) (inside : hi ≤ xs.length) :
    (splice xs lo hi ys).length = xs.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop,len]; omega

theorem spliceOut (len : ys.length = hi - lo) (le : lo ≤ hi) (inside : hi ≤ xs.length)
    (out : i < lo ∨ hi ≤ i) : (splice xs lo hi ys)[i]? = xs[i]? := by
  rcases out with low | high
  · have : i < (xs.take lo).length := by simp; omega
    rw [splice,List.append_assoc,List.getElem?_append_left this,List.getElem?_take_of_lt low]
  · have : (xs.take lo ++ ys).length ≤ i := by simp; omega
    rw [splice,List.getElem?_append_right this,List.getElem?_drop]
    congr 1
    simp only [List.length_append,List.length_take]; omega

theorem spliceIn (len : ys.length = hi - lo) (le : lo ≤ hi) (inside : hi ≤ xs.length)
    (low : lo ≤ i) (high : i < hi) : (splice xs lo hi ys)[i]? = ys[i-lo]? := by
  have one : i < (xs.take lo ++ ys).length := by simp; omega
  have two : (xs.take lo).length ≤ i := by simp; omega
  rw [splice,List.getElem?_append_left one,List.getElem?_append_right two]
  congr 1
  simp only [List.length_take]; omega

theorem spliceMem (h : x ∈ splice xs lo hi ys) : x ∈ xs ∨ x ∈ ys := by
  simp only [splice,List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (List.mem_of_mem_take h)
  · exact .inr h
  · exact .inl (List.mem_of_mem_drop h)

/-- The paths of the elements from `lo` up to `hi`. -/
def Elems (path : List Nat) (lo hi : Nat) (rho : List Nat) : Prop := ∃ i, lo ≤ i ∧ i < hi ∧ rho = path ++ [i]

theorem spliceLook (seen : get path v = some (.node k xs)) (len : ys.length = hi - lo) (le : lo ≤ hi)
    (inside : hi ≤ xs.length) (write : patch path v (.node k (splice xs lo hi ys)) = some w) :
    Edit (Elems path lo hi) v w := by
  intro pi no
  by_cases under : path <+: pi
  · obtain ⟨rest,rfl⟩ := under
    simp only [look,getAppend,seen,written write,Option.bind_some]
    cases rest with
    | nil => simp [get,Value.kind,Value.children,spliceLength len le inside]
    | cons j rest =>
      have out : j < lo ∨ hi ≤ j := by
        by_cases low : j < lo
        · exact .inl low
        · by_cases high : hi ≤ j
          · exact .inr high
          · exact absurd ⟨path ++ [j],⟨j,by omega,by omega,rfl⟩,rest,by simp⟩ no
      simp only [get,spliceOut len le inside out]
  · exact patchLook write under

/-! A write at a place. -/

theorem alignedWalk (go : Walk s root acc v q pi x) : aligned q = true := by
  induction go with
  | here => rfl
  | step opens _ _ ih => rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simpa [aligned] using ih

theorem alignedAppend {a b : List Proj} (one : aligned a = true) : aligned (a ++ b) = aligned b := by
  fun_induction aligned a <;> simp_all [aligned]

theorem deepAppend {a b : List Proj} : deep (a ++ b) = deep a + deep b := by
  fun_induction deep a <;> simp_all [deep]
  omega


/-- `v` becomes `w` by a write at `q`. The new parts are complete if `live`
    and own nothing if `bare`. `n` bounds from below how deep they are. -/
structure Changed (s : Store) (q : Place) (W : List Nat → Prop) (live bare : Prop) (n : Nat) (v w : Value) : Prop where
  fit : aligned q.proj = true
  edit : Edit W v w
  way : ∀ rho, W rho → n ≤ rho.length ∧ ∃ r y, Walk s q.localId [] v q.proj r y ∧ r <+: rho
  inner : ∀ r y pi z, Walk s q.localId [] v q.proj r y → r <+: pi → ¬Under W pi → get pi w = some z →
    z.kind ≠ .hole ∧ (bare → z.kind.owns = [])
  new : ∀ pi z, Under W pi → get pi w = some z → (live → z.kind ≠ .hole) ∧ (bare → z.kind.owns = [])

theorem Changed.ends (c : Changed s l W live bare n v w) (go : Walk s l.localId [] v l.proj pi x) :
    ∀ rho, W rho → rho <+: pi → rho = pi := by
  intro rho inside le
  obtain ⟨_,r,y,walk,le'⟩ := c.way rho inside
  have one := le.length_le
  have two := le'.length_le
  rw [deepWalk go] at one
  rw [deepWalk walk] at two
  exact le.eq_of_length (by rw [deepWalk go]; omega)

theorem Changed.over (c : Changed s l W live bare n v w) (go : Walk s l.localId [] v l.proj pi x) :
    ∃ y, Walk s l.localId [] w l.proj pi y := crossed c.edit go (c.ends go)

theorem Changed.back (c : Changed s l W live bare n v w) (go : Walk s l.localId [] w l.proj pi x) :
    ∃ y, Walk s l.localId [] v l.proj pi y := by
  refine crossed c.edit.symm go fun rho inside le => ?_
  obtain ⟨_,r,y,walk,le'⟩ := c.way rho inside
  have one := le.length_le
  have two := le'.length_le
  rw [deepWalk go] at one
  rw [deepWalk walk] at two
  exact le.eq_of_length (by rw [deepWalk go]; omega)

/-- The value of the place owns nothing if the new parts own nothing. -/
theorem Changed.tidy (c : Changed s l W live bare n v w) (b : bare) (go : Walk s l.localId [] w l.proj pi x) :
    x.owners = [] := by
  obtain ⟨y,walk⟩ := c.back go
  refine barely x fun sigma z seen => ?_
  have whole : get (pi ++ sigma) w = some z := by rw [getAppend,reads go]; exact seen
  by_cases under : Under W (pi ++ sigma)
  · exact (c.new _ _ under whole).2 b
  · exact (c.inner _ _ _ _ walk (List.prefix_append ..) under whole).2 b

theorem nodeChange (go : Walk s l.localId [] v l.proj path x) (one : solo l.proj = true)
    (write : patch path v new = some w) :
    Changed s l (· = path) (new.live = true) (new.owners = []) (depth l false) v w where
  fit := alignedWalk go
  edit pi no := patchLook write fun le => no ⟨path,rfl,le⟩
  way rho eq := by
    subst eq
    exact ⟨by rw [deepWalk go]; simp [depth],_,_,go,List.prefix_refl _⟩
  inner r y pi z walk le no := by
    rw [(sameWalk walk go one).1] at le
    exact absurd ⟨path,rfl,le⟩ no
  new pi z under seen := by
    obtain ⟨_,rfl,rest,rfl⟩ := under
    rw [getAppend,written write] at seen
    exact ⟨fun live => liveGet live seen,fun none => bareGet none seen⟩

/-! The array that an access to elements names. -/

theorem cutEq {q base : List Proj} (h : cut q = some (base,lo,hi)) : q = base ++ [.Range lo hi] := by
  fun_induction cut q generalizing base with
  | case1 => contradiction
  | case2 => cases h; rfl
  | case3 z r _ ih =>
    simp only [Option.map_eq_some_iff,Prod.mk.injEq,Prod.exists] at h
    obtain ⟨b,_,_,eq,rfl,rfl,rfl⟩ := h
    rw [List.cons_append,← ih eq]

theorem singleAppend {a b : List Proj} : solo (a ++ b) = (solo a && solo b) := by simp [solo]

theorem cutSingle {q base : List Proj} (h : cut q = some (base,lo,hi)) : solo q = false := by
  rw [cutEq h,singleAppend]; simp [solo]

/-- What `rowAt` finds, in terms of walks. `slot` is the value of the local. -/
structure Spans (s : Store) (q : Place) (v : Value) (w : Row) : Prop where
  fit : aligned q.proj = true
  node : get w.path v = some (.node w.kind w.elems)
  isRow : w.kind.row = true
  low : w.lo ≤ w.hi
  high : w.hi ≤ w.elems.length
  deep : depth q true = w.path.length + 1
  walk : ∀ r y, Walk s q.localId [] v q.proj r y →
    (r = w.path ∧ w.lo = 0 ∧ w.hi = w.elems.length ∧ solo q.proj = true) ∨ Elems w.path w.lo w.hi r
  reach : ∀ i, w.lo ≤ i → i < w.hi → ∃ r y, Walk s q.localId [] v q.proj r y ∧ r <+: w.path ++ [i]

theorem locatedWalk {root : Value} (ok : locate s l = some (root,path,x)) :
    Walk s l.localId [] root l.proj path x := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨root,_,path,found,x,seen,rfl,rfl,rfl⟩ := ok
  obtain ⟨pi,y,rfl,go⟩ := walks found
  rw [reads go] at seen
  cases seen
  exact go

theorem resolvedSingle (ok : resolve s root q acc v = some path) : solo q = true := by
  fun_induction resolve s root q acc v
  case case1 => rfl
  case case3 ih => simpa [solo] using ih ok
  case case7 => contradiction
  all_goals
    rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    simp only [solo,List.all_cons,Bool.true_and]
  case case2 => obtain ⟨_,_,ok⟩ := ok; exact ih _ ok
  case case4 => obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := ok; exact ih _ _ ok
  case case5 => obtain ⟨_,_,_,_,ok⟩ := ok; exact ih _ ok
  case case6 => obtain ⟨_,_,ok⟩ := ok; exact ih ok

theorem locatedSingle {root : Value} (ok : locate s l = some (root,path,x)) : solo l.proj = true := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,found,_⟩ := ok
  exact resolvedSingle found

theorem rangeWalk : Walk s root acc v [.Range lo hi] pi x ↔
    ∃ k xs i, v = .node k xs ∧ Opens s root acc k xs.length [.Range lo hi] i ∧ xs[i]? = some x ∧ pi = [i] := by
  constructor
  · intro go
    generalize eq : [Proj.Range lo hi] = q at go
    cases go with
    | here => contradiction
    | step opens child rest =>
      rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      obtain ⟨rfl,rfl⟩ := sameWalk rest .here rfl
      exact ⟨_,_,_,rfl,opens,child,rfl⟩
  · rintro ⟨k,xs,i,rfl,opens,child,rfl⟩
    exact .step (q := [_]) (r := []) opens child .here

theorem spans {w : Row} (ok : rowAt s l = some w) : Spans s l w.root w := by
  obtain ⟨slot,seen,isRow,low,high⟩ := rowed ok
  unfold rowAt at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,allowed] at ok
  · obtain ⟨⟨root,path,x⟩,found,_,_,rfl⟩ := ok
    have go := locatedWalk found
    have one := locatedSingle found
    refine ⟨alignedWalk go,seen,isRow,low,high,by simp [depth,one,deepWalk go],fun r y walk => .inl ?_,fun i _ _ =>
      ⟨path,x,go,List.prefix_append ..⟩⟩
    exact ⟨(sameWalk walk go one).1,rfl,rfl,one⟩
  · rename_i base lo hi eq
    obtain ⟨⟨root,path,x⟩,found,_,_,a,first,b,second,_,⟨t1,t2,le,fit⟩,rfl⟩ := ok
    have go := locatedWalk found
    have one := locatedSingle found
    obtain ⟨k,xs⟩ := x
    have shape := cutEq eq
    refine ⟨by rw [shape,alignedAppend (alignedWalk go)]; rfl,seen,isRow,low,high,?_,fun r y walk => .inr ?_,fun i low high => ?_⟩
    · rw [depth,cutSingle eq,shape,deepAppend,← deepWalk go]
      simp [deep]
    · rw [shape] at walk
      obtain ⟨r1,r2,z,rfl,front,last⟩ := divided (alignedWalk go) walk
      obtain ⟨rfl,rfl⟩ := sameWalk front go one
      obtain ⟨_,_,i,_,opens,_,rfl⟩ := rangeWalk.mp last
      obtain ⟨_,a',b',first',second',_,_,rest⟩ := opensRange.mp opens
      rw [first] at first'; rw [second] at second'
      cases first'; cases second'
      exact ⟨i,rest.1,rest.2.1,rfl⟩
    · have lt : i < xs.length := Nat.lt_of_lt_of_le high fit
      refine ⟨path ++ [i],xs[i],?_,List.prefix_refl _⟩
      rw [shape]
      exact joined go (rangeWalk.mpr ⟨k,xs,i,rfl,opensRange.mpr ⟨isRow,a,b,first,second,by simpa using t1,
        by simpa using t2,low,high,fit⟩,List.getElem?_eq_getElem lt,rfl⟩)

/-- The elements that an access names receive new values. -/
theorem rowChange {w : Row} {bare : Prop} (ok : rowAt s l = some w) (len : ys.length = w.hi - w.lo)
    (free : bare → (∀ y ∈ ys, y.owners = []) ∧ (solo l.proj = true → w.kind.owns = []))
    (write : w.fill ys = some z) : Changed s l (Elems w.path w.lo w.hi) (∀ y ∈ ys, y.live = true)
      bare (depth l true) w.root z := by
  have sp := spans ok
  have edit : Edit (Elems w.path w.lo w.hi) w.root z := spliceLook sp.node len sp.low sp.high write
  have seen := written write
  refine ⟨sp.fit,edit,?_,?_,?_⟩
  · rintro rho ⟨i,low,high,rfl⟩
    exact ⟨by rw [sp.deep]; simp,sp.reach i low high⟩
  · intro r y pi z' walk le no got
    rcases sp.walk r y walk with ⟨rfl,lo0,hi0,one⟩ | elem
    · obtain ⟨rest,rfl⟩ := le
      rw [getAppend,seen,Option.bind_some] at got
      cases rest with
      | nil =>
        cases got
        exact ⟨fun gap => by
          have := sp.isRow
          simp only [Value.kind] at gap
          rw [gap] at this; simp [Kind.row] at this,fun b => (free b).2 one⟩
      | cons j rest =>
        simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
        obtain ⟨c,child,_⟩ := got
        have lt := (List.getElem?_eq_some_iff.mp child).choose
        rw [show w.elems.take w.lo ++ ys ++ w.elems.drop w.hi = splice w.elems w.lo w.hi ys from rfl,
          spliceLength len sp.low sp.high] at lt
        exact absurd ⟨w.path ++ [j],⟨j,by omega,by omega,rfl⟩,rest,by simp⟩ no
    · exact absurd ⟨r,elem,le⟩ no
  · rintro pi z' ⟨_,⟨i,low,high,rfl⟩,rest,rfl⟩ got
    rw [List.append_assoc,getAppend,seen,Option.bind_some] at got
    simp only [List.cons_append,List.nil_append,get,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
    obtain ⟨c,child,got⟩ := got
    rw [show w.elems.take w.lo ++ ys ++ w.elems.drop w.hi = splice w.elems w.lo w.hi ys from rfl,
      spliceIn len sp.low sp.high low high] at child
    have member := List.mem_of_getElem? child
    exact ⟨fun live => liveGet (live c member) got,fun b => bareGet ((free b).1 c member) got⟩

#print axioms crossed
#print axioms nodeChange
#print axioms rowChange
end Makoto.S1.Raw.Full.Static
