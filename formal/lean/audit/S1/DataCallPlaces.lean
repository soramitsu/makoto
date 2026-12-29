import DataCallZone

/-! Loans of any checked place, of a range of an array and of an array as a
    slice. The loans of one call may part at index locals. The obligation
    `Disjoint` says that these parts are apart. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- An array or a vector is lent as a slice of its element type. -/
def stretch : Ty → Ty → Bool
  | .Array e n,.Slice e' => decide (e = e' ∧ n < 2^64)
  | .Vec e,.Slice e' => decide (e = e')
  | _,_ => false

variable (p : Program) (f h : Func) (pre : St)

/-- Whether a place of type `a` may be lent where the referent has type `t`.
    A shared loan may see through refinements. -/
def suits (shared : Bool) (a t : Ty) : Bool :=
  if shared then decide (strip p 64 a = strip p 64 t) || stretch (strip p 64 a) (strip p 64 t)
  else decide (a = t) || stretch a t

/-- One argument. Loans are judged in the state `pre` before the call. An
    exclusive loan leaves a hole in the running state `st`. A loan to a slice
    is one of elements. -/
def lendAtWith (constants : Bool) (st : St) (k : Nat) (m : ParamMode) (t : Ty) : Arg → Option (List (Nat × Place × Ty) × St)
  | .Value o => do
    let (a,u) ← operand p f st o
    guard (m = .Value ∧ a = t)
    return ([],u)
  | .Shared q => do
    let a ← spot p f pre q
    guard (m = .Ref ∧ pre.ready q ∧ suits p true a t)
    return ([],st)
  | .Const i => do
    guard (constants ∧ m = .Ref ∧ t = .Slice (.Int .U8))
    let _ ← Constant.bytes p i
    return ([],st)
  | .Mut q => do
    let a ← spot p f pre q
    guard (m = .RefMut ∧ writable f q.localId ∧ pre.ready q ∧ suits p false a t)
    return ([(k,q,t)],← st.gap q (sliced p t) (plain p a || !sliced p t))
  | _ => none

abbrev lendAt := lendAtWith p f pre false

def lendManyWith (constants : Bool) : St → Nat → List Param → List Arg → Option (List (Nat × Place × Ty) × St)
  | st,_,[],[] => some ([],st)
  | st,k,q::qs,a::as => do
    let d ← h.locals[k]?
    let (x,u) ← lendAtWith p f pre constants st k q.mode d.ty a
    let (xs,w) ← lendManyWith constants u (k+1) qs as
    return (x++xs,w)
  | _,_,_,_ => none

abbrev lendMany := lendManyWith p f h pre false

/-- Every lent place receives a complete value of the type of its parameter. -/
def refill : List (Nat × Place × Ty) → St → Option St
  | [],st => some st
  | (_,q,t)::r,st => do
    let a ← spot p f pre q
    refill r (← st.fill q (plain p t && plain p a) (sliced p t))

/-- Checked places of any mode. -/
def placesWith (constants : Bool) : Rule := fun p f st g args => do
  guard (settled args)
  let (xs,u) ← lendManyWith p f g st constants st 0 g.params args
  refill p f st xs u

/-- The original checker does not admit constant arguments. -/
abbrev places : Rule := placesWith false

variable {constants : Bool} {p f h pre} {st u w : St} {s t : Store} {k l root : Nat} {qs : List Param} {as : List Arg} {a : Arg}
variable {ty e : Ty} {o : Operand} {v x y new : Value} {m : ParamMode} {xs : List (Nat × Place × Ty)} {q r : Place}
variable {pi rho path : List Nat} {z : Zone} {n : Option Nat} {S : Nat → Nat}

/-! Types of loans. -/

/-- The cases of `suits`, up to refinements. The number is the length of an
    array. -/
def Suits (p : Program) (a t : Ty) : Prop :=
  strip p 64 a = strip p 64 t ∨ ∃ e n, Static.row p a = some (e,n) ∧ strip p 64 t = .Slice e ∧ ∀ k, n = some k → k < 2^64

theorem stretched {a t : Ty} (ok : stretch (strip p 64 a) (strip p 64 t) = true) :
    ∃ e n, Static.row p a = some (e,n) ∧ strip p 64 t = .Slice e ∧ ∀ k, n = some k → k < 2^64 := by
  unfold Static.row
  generalize strip p 64 a = a at ok ⊢
  generalize strip p 64 t = t at ok ⊢
  unfold stretch at ok
  split at ok <;> try contradiction
  · simp only [decide_eq_true_eq] at ok
    obtain ⟨rfl,small⟩ := ok
    exact ⟨_,_,rfl,rfl,fun k eq => by cases eq; exact small⟩
  · simp only [decide_eq_true_eq] at ok
    subst ok
    exact ⟨_,_,rfl,rfl,by simp⟩

theorem unrefined {a t : Ty} (ok : stretch a t = true) : strip p 64 a = a ∧ strip p 64 t = t := by
  unfold stretch at ok
  split at ok <;> try contradiction
  all_goals exact ⟨by simp [strip],by simp [strip]⟩

theorem suited {shared : Bool} {a t : Ty} (ok : suits p shared a t = true) : Suits p a t := by
  cases shared <;> simp only [suits,Bool.false_eq_true,if_false,if_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  · rcases ok with rfl | ok
    · exact .inl rfl
    · obtain ⟨one,two⟩ := unrefined (p := p) ok
      exact .inr (stretched (by rw [one,two]; exact ok))
  · exact ok.imp id stretched

theorem slicedShape {t : Ty} (yes : sliced p t = true) : ∃ e, strip p 64 t = .Slice e := by
  unfold sliced at yes
  split at yes <;> try contradiction
  exact ⟨_,by assumption⟩

/-- A loan to a slice is one of the elements of an array. -/
theorem Suits.row {a t : Ty} (ok : Suits p a t) (yes : sliced p t = true) :
    ∃ e n, Static.row p a = some (e,n) ∧ strip p 64 t = .Slice e ∧ ∀ k, n = some k → k < 2^64 := by
  obtain ⟨e,shape⟩ := slicedShape yes
  rcases ok with same | ⟨e',n,elem,slice,small⟩
  · exact ⟨e,none,by simp [Static.row,same,shape],shape,by simp⟩
  · exact ⟨e',n,elem,slice,small⟩

theorem Suits.node {a t : Ty} (ok : Suits p a t) (no : sliced p t = false) : strip p 64 a = strip p 64 t :=
  ok.resolve_right fun ⟨_,_,_,slice,_⟩ => by simp [sliced,slice] at no

/-- A range is lent to a slice only. -/
theorem ranged {a t : Ty} (types : spot p f pre q = some a) (ok : Suits p a t) (part : partly q (sliced p t) = true) :
    sliced p t = true := by
  cases yes : sliced p t with
  | true => rfl
  | false =>
    simp only [partly,yes,Bool.false_or,Option.isSome_iff_exists] at part
    obtain ⟨⟨base,lo,hi⟩,part⟩ := part
    simp only [spot,part,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at types
    obtain ⟨_,_,e,_,_,_,_,rfl⟩ := types
    have := ok.node yes
    simp [sliced,← this,strip] at yes

theorem sole {a t : Ty} (types : spot p f pre q = some a) (part : partly q (sliced p t) = false) :
    sliced p t = false ∧ Static.place p f pre q = some a := by
  simp only [partly,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at part
  exact ⟨part.1,by simpa [spot,part.2] using types⟩

theorem elemsAt {d : LocalDecl} (decl : h.locals[k]? = some d) : elems p h k = sliced p d.ty := by
  simp only [elems,decl,Option.any_some,slicesIff,sliced]
  cases strip p 64 d.ty <;> rfl

theorem rowSize {w : Row} (found : rowAt s q = some w) : w.value.children.length = w.hi - w.lo := by
  obtain ⟨_,_,_,low,high⟩ := rowed found
  simp only [Row.value,Value.children,List.length_drop,List.length_take]; omega

/-- The elements that an access names have the element type of the place, and
    others of this type may replace them. -/
theorem rowTyped {a : Ty} {w : Row} (types : spot p f pre q = some a) (elem : Static.row p a = some (e,n))
    (found : rowAt s q = some w) (typed : ∀ d, f.locals[q.localId]? = some d → Has p true d.ty w.root) :
    ∃ d, f.locals[q.localId]? = some d ∧ (solo q.proj = true → plain p a = true → w.kind.owns = []) ∧
      (∀ x ∈ w.elems, Has p true e x) ∧
      ∀ ys z, ys.length = w.hi - w.lo → (∀ y ∈ ys, Has p true e y) → w.fill ys = some z → Has p true d.ty z := by
  obtain ⟨_,_,_,low,high⟩ := rowed found
  unfold rowAt at found
  split at found <;> rename_i whole <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,allowed] at found
  · obtain ⟨⟨root,path,⟨k,xs⟩⟩,found,_,isRow,rfl⟩ := found
    simp only [spot,whole,Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨d,decl,types⟩ := types
    obtain ⟨good,back⟩ := lands (locatedWalk found) (typed d decl) types
    obtain ⟨_,_,eq,_,owns,_,_,all,_⟩ := ofRow elem good (rowKind isRow)
    cases eq
    exact ⟨d,decl,fun _ => owns,all,Static.refilled elem isRow good low high back⟩
  · obtain ⟨⟨root,path,⟨k,xs⟩⟩,found,_,isRow,_,_,_,_,_,_,rfl⟩ := found
    simp only [spot,whole,Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq,Prod.exists] at types
    obtain ⟨bt,⟨d,decl,types⟩,t,n',shape,_,_,rfl⟩ := types
    obtain ⟨good,back⟩ := lands (locatedWalk found) (typed d decl) types
    obtain ⟨_,_,eq,_,_,_,_,all,_⟩ := ofRow shape good (rowKind isRow)
    cases eq
    have elem : t = e ∧ none = n := by simpa [Static.row,strip] using elem
    obtain ⟨rfl,rfl⟩ := elem
    exact ⟨d,decl,fun one => absurd one (by rw [cutSingle whole]; simp),all,Static.refilled shape isRow good low high back⟩

/-- A checked place that no dropped part overlaps shows a complete value of
    the type of the parameter. -/
theorem shows {a t : Ty} (m : Models p f st s) (types : spot p f st q = some a) (ok : Suits p a t)
    (safe : st.ready q = true) : ∃ z x, Sees s q (sliced p t) z x ∧ Has p false t x := by
  cases part : partly q (sliced p t) with
  | false =>
    obtain ⟨no,types⟩ := sole types part
    obtain ⟨v,_,pi,x,at',_,go,found,_,good,_⟩ := complete' m types safe
    refine ⟨_,x,.node part (locatedSingle found) at' go,?_⟩
    rw [← stripHas (n := 64)] at good ⊢
    rwa [← ok.node no]
  | true =>
    obtain ⟨e,n,elem,shape,small⟩ := ok.row (ranged types ok part)
    obtain ⟨d,w,win⟩ := windowed m types elem (readyReaches safe) fun _ _ _ _ at' go => readyFull m safe at' go
    obtain ⟨_,_,_,low,high⟩ := rowed win.found
    refine ⟨_,_,.row part win.found,?_⟩
    rw [← stripHas (n := 64),shape]
    refine .slice ?_ fun x inside => complete (win.inner x (List.mem_of_mem_take (List.mem_of_mem_drop inside)))
      (intactRow m win.found safe x inside)
    simp only [List.length_drop,List.length_take]
    have : min w.hi w.elems.length - w.lo = w.hi - w.lo := by omega
    rw [this]
    cases n with
    | none => exact win.small rfl
    | some k => rw [win.size k rfl]; exact small k rfl

/-! One access writes. -/

/-- `t` is `s` after `new` was stored through an access. -/
def Written (s : Store) (q : Place) (slice : Bool) (new : Value) (t : Store) : Prop :=
  if partly q slice then ∃ w y, rowAt s q = some w ∧ w.fill new.children = some y ∧ s.replace q.localId y = some t
  else ∃ root path x y, locate s q = some (root,path,x) ∧ patch path root new = some y ∧ s.replace q.localId y = some t

/-- The new value owns nothing, and neither does the vector around it. -/
def Bare (p : Program) (a t : Ty) (new : Value) : Prop := new.owners = [] ∧ (sliced p t = true → plain p a = true)

theorem writesAt {a t : Ty} (m : Models p f st s) (sees : Sees s q (sliced p t) z x) (types : spot p f pre q = some a)
    (ok : Suits p a t) (good : Has p true t new)
    (fit : partly q (sliced p t) = true → ∃ ys, new = .node .array ys ∧ ys.length = x.children.length)
    (rw' : Rewrites st u q (new.live = true) (Bare p a t new) (depth q (sliced p t))) :
    ∃ r, Written s q (sliced p t) new r ∧ Put s r q z.2 ∧ Sees r q (sliced p t) z new ∧ Models p f u r := by
  cases sees with
  | @node v x pi part one at' go =>
    obtain ⟨no,types⟩ := sole types part
    simp only [Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨d,decl,types⟩ := types
    obtain ⟨_,back⟩ := lands go (m.typed _ _ d at' decl) types
    obtain ⟨w,write⟩ := writes (new := new) (reads go)
    obtain ⟨r,store⟩ := stores (slotLt at') w
    have change := nodeChange go one write
    have bare : Bare p a t new = (new.owners = []) := propext ⟨fun b => b.1,fun b => ⟨b,fun yes => by rw [no] at yes; cases yes⟩⟩
    rw [no,bare] at rw'
    have typed : Has p true a new := by
      rw [← stripHas (n := 64)] at good ⊢
      rwa [ok.node no]
    refine ⟨r,?_,⟨v,w,at',change.edit,store⟩,?_,writeModels m rw' at' change store decl (back _ _ typed write)⟩
    · simp only [Written,part,Bool.false_eq_true,if_false]
      exact ⟨v,pi,x,w,locatedOf one at' go,write,store⟩
    · obtain ⟨y,walk⟩ := change.over go
      have : y = new := by
        have one := reads walk
        rw [written write] at one; exact (Option.some.inj one).symm
      subst this
      exact .node part one (slotEq store) (carried walk (agreeAll store rw'.self))
  | @row w part found =>
    have yes := ranged types ok part
    obtain ⟨e,n,elem,shape,_⟩ := ok.row yes
    obtain ⟨slot,seen,isRow,low,high⟩ := rowed found
    obtain ⟨ys,rfl,len⟩ := fit part
    have len : ys.length = w.hi - w.lo := len.trans (rowSize found)
    obtain ⟨d,decl,owns,_,back⟩ := rowTyped types elem found fun d decl => m.typed _ _ d slot decl
    have typed : ∀ y ∈ ys, Has p true e y := by
      rw [← stripHas (n := 64),shape] at good
      cases good with
      | slice _ all => exact all
    obtain ⟨z,write⟩ : ∃ z, w.fill ys = some z := writes seen
    obtain ⟨r,store⟩ := stores (slotLt slot) z
    have change := rowChange (bare := Bare p a t (.node .array ys)) found len
      (fun b => ⟨(ownersNil.mp b.1).2,fun one => owns one (b.2 yes)⟩) write
    have live : ((Value.node .array ys).live = true) = (∀ y ∈ ys, y.live = true) := propext
      (liveNode.trans ⟨fun h => h.2,fun h => ⟨by simp,h⟩⟩)
    rw [live,yes] at rw'
    have stem : ¬Under (Elems w.path w.lo w.hi) w.path := by
      rintro ⟨_,⟨i,_,_,rfl⟩,le⟩
      have := le.length_le
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega
    refine ⟨r,?_,⟨w.root,z,slot,change.edit,store⟩,?_,writeModels m rw' slot change store decl (back ys z len typed write)⟩
    · simp only [Written,part,if_true]
      exact ⟨w,z,found,write,store⟩
    · obtain ⟨w',found',root,path,kind,lo,hi,size⟩ := rowCarry found (slotEq store) (agreeAll store rw'.self) change.edit stem
      have seen' := (rowed found').2.1
      rw [root,path,written write] at seen'
      simp only [Option.some.injEq,Value.node.injEq] at seen'
      have value : w'.value = .node .array ys := by
        simp only [Row.value,← seen'.2,lo,hi]
        congr 1
        have front : (w.elems.take w.lo ++ ys).length = w.hi := by simp only [List.length_append,List.length_take]; omega
        have start : (w.elems.take w.lo).length = w.lo := by simp only [List.length_take]; omega
        rw [List.take_left' front,List.drop_left' start]
      have := Sees.row (slice := sliced p t) part found'
      rwa [path,lo,hi,value] at this

/-- What a loan leaves at its place: a hole, or a hole for each element. -/
def blank (q : Place) (slice : Bool) (v : Value) : Value :=
  if partly q slice then .node .array (List.replicate v.children.length empty) else empty

theorem blankFree {slice : Bool} : (blank q slice v).owners = [] := by
  unfold blank
  split
  · exact ownersNil.mpr ⟨rfl,fun x inside => by rw [List.eq_of_mem_replicate inside]; exact noHole⟩
  · exact noHole

/-- An exclusive loan takes the value that its place shows. -/
theorem lendsAt {a t : Ty} (m : Models p f st s) (sees : Sees s q (sliced p t) z x) (types : spot p f pre q = some a)
    (ok : Suits p a t) (good : Has p false t x) (gap : st.gap q (sliced p t) (plain p a || !sliced p t) = some u) :
    ∃ r, take s q (sliced p t) = some (x,r) ∧ Put s r q z.2 ∧ Sees r q (sliced p t) z (blank q (sliced p t) x) ∧
      Models p f u r := by
  have live := hasLive good
  have typed : Has p true t (blank q (sliced p t) x) := by
    unfold blank
    split
    · rename_i part
      obtain ⟨e,_,_,shape,_⟩ := ok.row (ranged types ok part)
      rw [← stripHas (n := 64),shape] at good ⊢
      cases good with
      | gap no => contradiction
      | slice len _ =>
        exact .slice (by simpa [Value.children] using len) fun y inside => by
          rw [List.eq_of_mem_replicate inside]; exact .gap rfl
    · exact .gap rfl
  obtain ⟨r,wrote,put,sees',models⟩ := writesAt m sees types ok typed
    (fun part => ⟨List.replicate x.children.length empty,by simp [blank,part],by simp⟩)
    (emptied gap fun flag => ⟨blankFree,fun yes => by simpa [yes] using flag⟩)
  refine ⟨r,?_,put,sees',models⟩
  cases sees with
  | @node v x pi part one at' go =>
    simp only [Written,part,Bool.false_eq_true,if_false] at wrote
    obtain ⟨_,_,_,y,found,write,store⟩ := wrote
    rw [locatedOf one at' go] at found; cases found
    simp only [blank,part,Bool.false_eq_true,if_false] at write
    simp [take,part,locatedOf one at' go,live,guard,write,store]
  | @row w part found =>
    simp only [Written,part,if_true] at wrote
    obtain ⟨_,y,found',write,store⟩ := wrote
    rw [found] at found'; cases found'
    rw [blank,if_pos part,rowSize found] at write
    simp only [Value.children] at write
    simp [take,part,found,live,guard,write,store]

/-- A complete value comes back to its place. -/
theorem givesAt {a t : Ty} {old : Value} (m : Models p f st s) (sees : Sees s q (sliced p t) z (blank q (sliced p t) old))
    (types : spot p f pre q = some a) (ok : Suits p a t) (good : Has p false t new)
    (size : sliced p t = true → new.children.length = old.children.length)
    (fill : st.fill q (plain p t && plain p a) (sliced p t) = some u) :
    ∃ r, give s q new = some r ∧ Put s r q z.2 ∧ Sees r q (sliced p t) z new ∧ Models p f u r := by
  have live := hasLive good
  have shape : partly q (sliced p t) = true → ∃ ys, new = .node .array ys ∧ ys.length = old.children.length := fun part => by
    have yes := ranged types ok part
    obtain ⟨e,_,_,shape,_⟩ := ok.row yes
    have good := good
    rw [← stripHas (n := 64),shape] at good
    cases good with
    | gap no => contradiction
    | slice => exact ⟨_,rfl,size yes⟩
  obtain ⟨r,wrote,put,sees',models⟩ := writesAt m sees types ok (widen good)
    (fun part => by obtain ⟨ys,eq,len⟩ := shape part; exact ⟨ys,eq,by simp [blank,part,Value.children,len]⟩)
    (filled' fill live fun flag => by
      simp only [Bool.and_eq_true] at flag
      exact ⟨freeOwners flag.1 good,fun _ => flag.2⟩)
  refine ⟨r,?_,put,sees',models⟩
  cases part : partly q (sliced p t) with
  | false =>
    simp only [Written,part,Bool.false_eq_true,if_false] at wrote
    obtain ⟨root,path,x,y,found,write,store⟩ := wrote
    have hole : x = empty := by
      have := sees.same.2
      simpa [glance,part,found,blank] using this
    subst hole
    have none : rowAt s q = none := by
      simp only [partly,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at part
      simp [rowAt,part.2,found,Value.kind,Kind.row,guard]
    simp [give,none,assign,found,live,noHole,guard,write,store]
  | true =>
    simp only [Written,part,if_true] at wrote
    obtain ⟨w,y,found,write,store⟩ := wrote
    obtain ⟨ys,rfl,len⟩ := shape part
    have value : w.value = blank q (sliced p t) old := by
      have := sees.same.2
      simpa [glance,part,found] using this
    have size : ys.length = w.hi - w.lo := by
      rw [← rowSize found,value,blank,if_pos part,len]
      exact List.length_replicate.symm
    have free : w.value.owners = [] := by rw [value]; exact blankFree
    simp only [Value.children] at write
    simp [give,found,size,live,free,guard,write,store]

/-- A store through a checked loan keeps the sizes of slices. -/
theorem putFixed {a t : Ty} {r' : Store} (sees : Sees s q (sliced p t) z x) (types : spot p f pre q = some a)
    (ok : Suits p a t) (put : Put s r' q z.2) : Fixed p f s r' := by
  intro l d decl slice
  refine put.stays fun eq root => ?_
  subst eq
  cases sees with
  | @node v x pi part one at' go =>
    have empty : pi = [] := (show [] = pi from root).symm
    subst empty
    have none : q.proj = [] := Classical.byContradiction fun more => by
      have := deepPos (alignedWalk go) more
      rw [← deepWalk go] at this
      simp at this
    obtain ⟨no,types⟩ := sole types part
    simp only [Static.place,none,follow,decl,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at types
    subst types
    have := ok.node no
    simp only [sliced] at slice no
    rw [this] at slice
    rw [slice] at no; contradiction
  | row part found =>
    obtain ⟨_,_,_,eq⟩ := root
    simp at eq

/-! The accesses of the arguments. Their zones belong to the store `b` before
    the call, and they stay the same until every loan is back. -/

/-- A place, whether the argument needs it for itself, and whether the loan is
    one of elements. -/
abbrev Task := Place × Bool × Bool

def tasks (e : Bool) : Arg → List Task
  | .Value (.Copy l) => [(⟨l,[]⟩,false,false)]
  | .Value (.Move l) => [(⟨l,[]⟩,true,false)]
  | .Shared q => [(q,false,e)]
  | .Mut q => [(q,true,e)]
  | _ => []

def tasksOf (e : Nat → Bool) : Nat → List Arg → List Task
  | _,[] => []
  | k,a::as => tasks (e k) a ++ tasksOf e (k+1) as

theorem tasksUses {e : Bool} : (tasks e a).map (fun x => (x.1,x.2.1)) = uses a := by
  cases a <;> try rfl
  rename_i o; cases o <;> rfl

theorem tasksOfUses {e : Nat → Bool} : (tasksOf e k as).map (fun x => (x.1,x.2.1)) = as.flatMap uses := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => simp only [tasksOf,List.map_append,tasksUses,ih,List.flatMap_cons]

variable {b : Store} {ts us : List Task}

/-- The access still shows what it showed before the call. -/
def Shown (b s : Store) (x : Task) : Prop := Sees s x.1 x.2.2 (zone b x.1 x.2.2) (glance b x.1 x.2.2)

def Clear (b : Store) (x y : Task) : Prop := (x.2.1 || y.2.1) = true → x.1.localId = y.1.localId →
  Far (zone b x.1 x.2.2).2 (zone b y.1 y.2.2) ∧ Far (zone b y.1 y.2.2).2 (zone b x.1 x.2.2)

/-- `ts` changes nothing that does not belong to it. -/
def Frame (b : Store) (ts : List Task) (s t : Store) : Prop := ∀ q sl v,
  (∀ x ∈ ts, x.2.1 = true → mentions x.1.localId q.proj = false ∧
    (x.1.localId = q.localId → Far (zone b x.1 x.2.2).2 (zone b q sl))) →
  Sees s q sl (zone b q sl) v → Sees t q sl (zone b q sl) v

theorem Frame.refl : Frame b ts s s := fun _ _ _ _ h => h

theorem Frame.put {sl : Bool} (put : Put s t r (zone b r sl).2) (inside : (r,true,sl) ∈ ts) : Frame b ts s t :=
  fun _ _ _ far sees => sees.put put (far _ inside rfl).1 (far _ inside rfl).2

theorem Frame.step {r : Store} (one : Frame b ts s t) (two : Frame b us t r) : Frame b (ts ++ us) s r :=
  fun q sl v far sees => two q sl v (fun x i => far x (by simp [i])) (one q sl v (fun x i => far x (by simp [i])) sees)

theorem Frame.task {y : Task} (frame : Frame b ts s t)
    (free : ∀ x ∈ ts, x.2.1 = true → mentions x.1.localId y.1.proj = false) (clear : ∀ x ∈ ts, Clear b x y)
    (sees : Sees s y.1 y.2.2 (zone b y.1 y.2.2) v) : Sees t y.1 y.2.2 (zone b y.1 y.2.2) v :=
  frame _ _ _ (fun x i o => ⟨free x i o,fun eq => (clear x i (by simp [o]) eq).1⟩) sees

theorem Clear.symm {x y : Task} (h : Clear b x y) : Clear b y x := fun own eq =>
  (h (by rwa [Bool.or_comm]) eq.symm).symm

theorem viewsAt {sl : Bool} (sees : Sees s q sl z x) (live : x.live = true) : view s q sl = some x := by
  cases sees with
  | node part one at' go => simp [view,part,load,locatedOf one at' go,live,guard]
  | row part found => simp [view,part,found,live,guard]

theorem operandFrame {e : Bool} (ok : readOperand s o = some (v,t)) (shown : ∀ x ∈ tasks e (.Value o), Shown b s x) :
    Frame b (tasks e (.Value o)) s t := by
  cases o with
  | Const c =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,_,_,rfl⟩ := ok; exact .refl
  | Copy l =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,rfl⟩ := ok; exact .refl
  | Move l =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,store,_,rfl⟩ := ok
    have lt := (replaced store).1
    refine .put (r := ⟨l,[]⟩) (sl := false) ?_ (by simp [tasks])
    have sees := shown (⟨l,[]⟩,true,false) (by simp [tasks])
    unfold Shown at sees
    dsimp only at sees
    generalize zone b ⟨l,[]⟩ false = z at sees ⊢
    generalize glance b ⟨l,[]⟩ false = y at sees
    cases sees with
    | node part one at' go =>
      obtain ⟨rfl,_⟩ := sameWalk go .here rfl
      exact ⟨_,_,List.getElem?_eq_getElem lt,fun pi no => absurd ⟨[],rfl,List.nil_prefix⟩ no,store⟩
    | row part _ => simp [partly,cut] at part

/-- What one argument gives to the callee. The holes of `u` are those of `st`
    and the place that the argument has for itself. -/
theorem lentPlace (models : Models p f st s) (ok : lendAtWith p f pre constants st k m ty a = some (xs,u))
    (shown : ∀ x ∈ tasks (sliced p ty) a, Shown b s x)
    (types : ∀ q t a', spot p f pre q = some a' → Suits p a' t → pre.ready q = true → Has p false t (glance b q (sliced p t))) :
    ∃ v looks back t, pass p (sliced p ty) s k m a = some (v,looks,back,t) ∧ Models p f u t ∧ Has p false ty v ∧
      looks.map (·.1) = (if m = .Ref then [k] else []) ∧ back.map (·.1) = (if m = .RefMut then [k] else []) ∧
      back = xs.map (fun x => (x.1,some x.2.1)) ∧ Frame b (tasks (sliced p ty) a) s t ∧
      (∀ j q, (j,some q) ∈ looks → j = k ∧ (q,false,sliced p ty) ∈ tasks (sliced p ty) a ∧
        Sees t q (sliced p ty) (zone b q (sliced p ty)) v) ∧
      (∀ j q t', (j,q,t') ∈ xs → t' = ty ∧ j = k ∧ (q,true,sliced p ty) ∈ tasks (sliced p ty) a ∧
        (∃ a', spot p f pre q = some a' ∧ Suits p a' ty) ∧
        Sees t q (sliced p ty) (zone b q (sliced p ty)) (blank q (sliced p ty) v)) := by
  cases a with
  | Value o =>
    simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Prod.exists] at ok
    obtain ⟨_,_,read,_,⟨rfl,rfl⟩,rfl,rfl⟩ := ok
    obtain ⟨v,t,eq,good,models⟩ := operandOk models read
    exact ⟨v,[],[],t,by simp [pass,eq],models,good,by simp,by simp,rfl,operandFrame eq shown,by simp,by simp⟩
  | Shared q =>
    simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨a',place,_,⟨rfl,safe,suit⟩,rfl,rfl⟩ := ok
    have good := types q ty a' place (suited suit) safe
    have sees := shown (q,false,sliced p ty) (by simp [tasks])
    refine ⟨_,[(k,some q)],[],s,by simp only [pass,viewsAt sees (hasLive good)]; rfl,models,good,by simp,by simp,rfl,.refl,?_,by simp⟩
    intro j q' inside
    simp only [List.mem_singleton,Prod.mk.injEq,Option.some.injEq] at inside
    obtain ⟨rfl,rfl⟩ := inside
    exact ⟨rfl,by simp [tasks],sees⟩
  | Const i =>
    simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,⟨_,rfl,rfl⟩,bs,bytes,rfl,rfl⟩ := ok
    exact ⟨Constant.value bs,[(k,none)],[],s,by simp [pass,sliced,strip,guard,bytes],models,
      Constant.typed bytes,rfl,rfl,rfl,.refl,by simp,by simp⟩
  | Mut q =>
    simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨a',place,_,⟨rfl,_,safe,suit⟩,_,gap,rfl,rfl⟩ := ok
    have good := types q ty a' place (suited suit) safe
    have sees := shown (q,true,sliced p ty) (by simp [tasks])
    obtain ⟨r,got,put,sees',models⟩ := lendsAt models sees place (suited suit) good gap
    refine ⟨_,[],[(k,some q)],r,by simp only [pass,got]; rfl,models,good,by simp,by simp,rfl,
      .put put (by simp [tasks]),by simp,?_⟩
    intro j q' t' inside
    simp only [List.mem_singleton,Prod.mk.injEq] at inside
    obtain ⟨rfl,rfl,rfl⟩ := inside
    exact ⟨rfl,rfl,by simp [tasks],⟨a',place,suited suit⟩,sees'⟩
  | _ => simp [lendAtWith] at ok

/-- What all arguments give, and what is left in the caller. -/
theorem lentPlaces (models : Models p f st s) (ok : lendManyWith p f h pre constants st k qs as = some (xs,u))
    (shown : ∀ x ∈ tasksOf (elems p h) k as, Shown b s x)
    (types : ∀ q t a', spot p f pre q = some a' → Suits p a' t → pre.ready q = true → Has p false t (glance b q (sliced p t)))
    (free : ∀ x ∈ tasksOf (elems p h) k as, x.2.1 = true → ∀ y ∈ tasksOf (elems p h) k as, mentions x.1.localId y.1.proj = false)
    (apart : (tasksOf (elems p h) k as).Pairwise (Clear b)) :
    ∃ vs looks back t, lend p (elems p h) s k qs as = some (vs,looks,back,t) ∧ Models p f u t ∧
      looks.map (·.1) = params .Ref k qs ∧ back.map (·.1) = params .RefMut k qs ∧
      back = xs.map (fun x => (x.1,some x.2.1)) ∧ Frame b (tasksOf (elems p h) k as) s t ∧
      (∀ (i : Nat) v d, vs[i]? = some v → h.locals[k+i]? = some d → Has p false d.ty v) ∧
      (∀ j q, (j,some q) ∈ looks → ∃ i v, j = k+i ∧ vs[i]? = some v ∧ v.live = true ∧
        Sees t q (elems p h j) (zone b q (elems p h j)) v) ∧
      (xs.Pairwise fun x y => Clear b (x.2.1,true,sliced p x.2.2) (y.2.1,true,sliced p y.2.2)) ∧
      (∀ j q t', (j,q,t') ∈ xs → (q,true,sliced p t') ∈ tasksOf (elems p h) k as ∧
        (∃ a', spot p f pre q = some a' ∧ Suits p a' t') ∧ (∃ d, h.locals[j]? = some d ∧ d.ty = t') ∧
        ∃ i v, j = k+i ∧ vs[i]? = some v ∧
          Sees t q (sliced p t') (zone b q (sliced p t')) (blank q (sliced p t') v)) := by
  induction qs generalizing st s k as xs with
  | nil =>
    cases as <;> simp only [lendManyWith,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨[],[],[],s,rfl,models,rfl,rfl,rfl,.refl,by simp,by simp,by simp,by simp⟩
  | cons q qs ih =>
    cases as with
    | nil => simp [lendManyWith] at ok
    | cons a as =>
      simp only [lendManyWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨d,decl,x,mid,one,ys,_,rest,rfl,rfl⟩ := ok
      have flag := elemsAt (p := p) decl
      simp only [tasksOf,List.mem_append,List.pairwise_append,flag] at shown free apart
      have own : ∀ z ∈ tasks (sliced p d.ty) a, z.2.1 = true → ∀ y ∈ tasksOf (elems p h) (k+1) as,
          mentions z.1.localId y.1.proj = false := fun z i o y j => free z (.inl i) o y (.inr j)
      obtain ⟨v,l1,b1,r,pass',models,good,looks1,back1,places1,frame1,saw1,own1⟩ := lentPlace (k := k) models one
        (fun x i => shown x (.inl i)) types
      have later : ∀ y ∈ tasksOf (elems p h) (k+1) as, Shown b r y := fun y j =>
        frame1.task (fun x i o => own x i o y j) (fun x i => apart.2.2 x i y j) (shown y (.inr j))
      obtain ⟨vs,l2,b2,t,lend',models,looks2,back2,places2,frame2,types',saw2,sep2,own2⟩ := ih models rest later
        (fun x i o y j => free x (.inr i) o y (.inr j)) apart.2.1
      -- An access of the first argument after the other arguments.
      have still : ∀ z ∈ tasks (sliced p d.ty) a, ∀ v, Sees r z.1 z.2.2 (zone b z.1 z.2.2) v →
          Sees t z.1 z.2.2 (zone b z.1 z.2.2) v := fun z i v sees =>
        frame2.task (fun y j o => free y (.inr j) o z (.inl i)) (fun y j => (apart.2.2 z i y j).symm) sees
      refine ⟨v::vs,l1++l2,b1++b2,t,by simp [lend,flag,pass',lend'],models,?_,?_,by simp [places1,places2],
        ?_,?_,?_,?_,?_⟩
      · rw [List.map_append,looks1,looks2,params]; split <;> simp
      · rw [List.map_append,back1,back2,params]; split <;> simp
      · rw [tasksOf,flag]; exact frame1.step frame2
      · intro i w e here decl'
        cases i with
        | zero => simp at here; subst here; rw [Nat.add_zero,decl] at decl'; cases decl'; exact good
        | succ i => exact types' i w e (by simpa using here) (by rw [← decl']; congr 1; omega)
      · intro j q' inside
        rcases List.mem_append.mp inside with inside | inside
        · obtain ⟨rfl,mine,sees⟩ := saw1 j q' inside
          rw [flag]
          exact ⟨0,v,rfl,rfl,hasLive good,still _ mine v sees⟩
        · obtain ⟨i,w,rfl,here,live,sees⟩ := saw2 j q' inside
          exact ⟨i+1,w,by omega,by simpa using here,live,sees⟩
      · rw [List.pairwise_append]
        refine ⟨?_,sep2,?_⟩
        · cases x with
          | nil => simp
          | cons e es =>
            have none : es = [] := by
              have := congrArg List.length back1
              rw [places1] at this
              split at this <;> simp at this
              exact this
            subst none; simp
        · rintro ⟨n,q',t1⟩ in1 ⟨n',r',t2⟩ in2
          obtain ⟨rfl,_,one,_⟩ := own1 _ _ _ in1
          exact apart.2.2 _ one _ (own2 _ _ _ in2).1
      · intro j q' t' inside
        rcases List.mem_append.mp inside with inside | inside
        · obtain ⟨rfl,rfl,mine,types,sees⟩ := own1 j q' t' inside
          exact ⟨by rw [tasksOf,flag]; simp [mine],types,⟨d,decl,rfl⟩,0,v,rfl,rfl,still _ mine _ sees⟩
        · obtain ⟨mine,types,decl',i,w,rfl,here,sees⟩ := own2 j q' t' inside
          exact ⟨by simp only [tasksOf,List.mem_append]; exact .inr mine,types,decl',i+1,w,by omega,by simpa using here,sees⟩

/-- Every lent place receives its new value. `S` holds the sizes of the
    arguments. -/
theorem refilled {views : List Nat} {outs : List (Option Place × Value)} (models : Models p f u t)
    (ok : refill p f pre xs u = some w) (keys : outs.map (·.1) = xs.map (fun e => some e.2.1))
    (sep : xs.Pairwise fun x y => Clear b (x.2.1,true,sliced p x.2.2) (y.2.1,true,sliced p y.2.2))
    (free : ∀ x ∈ xs, x.2.1.localId ∉ views ∧ ∀ y ∈ xs, mentions x.2.1.localId y.2.1.proj = false)
    (each : ∀ (i : Nat) j q t' x, xs[i]? = some (j,q,t') → outs[i]? = some (some q,x) → Has p false t' x ∧
      (sliced p t' = true → x.children.length = S j))
    (spots : ∀ j q t', (j,q,t') ∈ xs → (∃ a', spot p f pre q = some a' ∧ Suits p a' t') ∧
      ∃ v, v.children.length = S j ∧ Sees t q (sliced p t') (zone b q (sliced p t')) (blank q (sliced p t') v)) :
    ∃ r, restore views outs t = some r ∧ Models p f w r ∧ Fixed p f t r := by
  induction xs generalizing u t outs with
  | nil =>
    cases outs with
    | nil => cases ok; exact ⟨t,rfl,models,fun _ _ _ _ => .refl⟩
    | cons _ _ => simp at keys
  | cons e xs ih =>
    obtain ⟨j,q,ty⟩ := e
    cases outs with
    | nil => simp at keys
    | cons o outs =>
      obtain ⟨q',x⟩ := o
      simp only [List.map_cons,List.cons.injEq] at keys
      obtain ⟨rfl,keys⟩ := keys
      simp only [refill,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨a',types,mid,fill,rest⟩ := ok
      obtain ⟨⟨a'',types',suit⟩,v,size,sees⟩ := spots j q ty (by simp)
      rw [types] at types'; cases types'
      obtain ⟨good,len⟩ := each 0 j q ty x rfl rfl
      obtain ⟨far,free'⟩ := free (j,q,ty) (by simp)
      obtain ⟨r,done,put,_,models⟩ := givesAt models sees types suit good (fun yes => (len yes).trans size.symm) fill
      have fixed := putFixed sees types suit put
      simp only [List.pairwise_cons] at sep
      obtain ⟨z,more,models,fixed'⟩ := ih models rest keys sep.2
        (fun a i => ⟨(free a (by simp [i])).1,fun b j => (free a (by simp [i])).2 b (by simp [j])⟩)
        (fun i j a t' x h1 h2 => each (i+1) j a t' x (by simpa using h1) (by simpa using h2))
        (fun j a t' i => by
          obtain ⟨types,v,size,sees⟩ := spots j a t' (by simp [i])
          exact ⟨types,v,size,sees.put put (free' (j,a,t') (by simp [i])) fun eq => (sep.1 _ i rfl eq).1⟩)
      refine ⟨z,?_,models,fun l d decl slice => (fixed l d decl slice).trans (fixed' l d decl slice)⟩
      dsimp only at far
      simp [restore,far,guard,done,more]

/-- A loan was judged in the state before the call, and an operand has a slot. -/
theorem judged (ok : lendManyWith p f h pre constants st k qs as = some (xs,u)) : ∀ x ∈ tasksOf (elems p h) k as,
    (x.1.proj = [] ∧ x.2.2 = false ∧ ∃ d, f.locals[x.1.localId]? = some d) ∨
    ∃ a t, spot p f pre x.1 = some a ∧ Suits p a t ∧ x.2.2 = sliced p t ∧ pre.ready x.1 = true := by
  induction qs generalizing st k as xs with
  | nil => cases as <;> simp [lendManyWith,tasksOf] at ok ⊢
  | cons q qs ih =>
    cases as with
    | nil => simp [lendManyWith] at ok
    | cons a as =>
      simp only [lendManyWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨d,decl,x,mid,one,ys,_,rest,rfl,rfl⟩ := ok
      intro z inside
      rw [tasksOf,List.mem_append,elemsAt decl] at inside
      refine inside.elim (fun inside => ?_) (ih rest z)
      cases a with
      | Value o =>
        cases o <;> simp only [tasks,List.mem_singleton,List.not_mem_nil] at inside <;> subst inside <;>
          simp only [lendAtWith,operand,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
        · obtain ⟨_,⟨d,decl,_⟩,_⟩ := one
          exact .inl ⟨rfl,rfl,d,decl⟩
        · obtain ⟨_,⟨d,decl,_⟩,_⟩ := one
          exact .inl ⟨rfl,rfl,d,decl⟩
      | Shared q =>
        simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at one
        obtain ⟨a,types,_,⟨_,safe,suit⟩,_⟩ := one
        simp only [tasks,List.mem_singleton] at inside; subst inside
        exact .inr ⟨a,d.ty,types,suited suit,rfl,safe⟩
      | Mut q =>
        simp only [lendAtWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at one
        obtain ⟨a,types,_,⟨_,_,safe,suit⟩,_⟩ := one
        simp only [tasks,List.mem_singleton] at inside; subst inside
        exact .inr ⟨a,d.ty,types,suited suit,rfl,safe⟩
      | _ => simp [tasks] at inside

theorem claimedUses {l : Nat} (inside : (q,true) ∈ uses a) (eq : q.localId = l) : l ∈ claimed a := by
  cases a with
  | Value o => cases o <;> simp_all [uses,claimed,moved]
  | _ => simp_all [uses,claimed]

/-- The obligation of a call: its loans are apart, and its values meet the
    precondition of an operation. -/
def Sound (p : Program) (_ g : Func) (s : Store) (args : List Arg) : Prop := Disjoint s args ∧ Asks p g s args

/-- The obligation as a test. -/
def due (p : Program) (g : Func) (s : Store) (args : List Arg) : Bool :=
  owed s args && (opOf g).all fun op => (lend p (elems p g) s 0 g.params args).all fun x => permits op x.1

theorem dueIff {g : Func} {args : List Arg} : due p g s args = true ↔ Sound p f g s args := by
  simp only [due,Bool.and_eq_true,owedIff,Sound,Asks,Option.all_eq_true]
  exact and_congr_right fun _ => ⟨fun h op vs looks back t is given => h op is _ given,
    fun h op is x given => h op x.1 x.2.1 x.2.2.1 x.2.2.2 is given⟩

theorem placesWithLend (constants : Bool) : Lends (placesWith constants) Sound where
  asks _ _ duty := duty.2
  ok := by
    intro p f g st u s args ty _ models sig ok far ⟨apart,_⟩
    simp only [placesWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,safe,xs,mid,given,home⟩ := ok
    simp only [settled,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_eq_eq_not,Bool.not_true] at safe
    obtain ⟨split,free⟩ := safe
    have toUse : ∀ {x : Task}, x ∈ tasksOf (elems p g) 0 args → (x.1,x.2.1) ∈ args.flatMap uses := fun {x} i => by
      rw [← tasksOfUses (e := elems p g) (k := 0)]; exact List.mem_map.mpr ⟨x,i,rfl⟩
    have free : ∀ x ∈ tasksOf (elems p g) 0 args, x.2.1 = true → ∀ y ∈ tasksOf (elems p g) 0 args,
        mentions x.1.localId y.1.proj = false := by
      intro x i o y j
      rcases free _ (toUse i) with no | all
      · dsimp only at no; rw [o] at no; cases no
      · exact all _ (toUse j)
    have types : ∀ q t a', spot p f st q = some a' → Suits p a' t → st.ready q = true →
        Shown s s (q,true,sliced p t) ∧ Has p false t (glance s q (sliced p t)) := by
      intro q t a' types suit safe
      obtain ⟨z,x,sees,good⟩ := shows models types suit safe
      exact ⟨sees.own,by rw [sees.same.2]; exact good⟩
    have shown : ∀ x ∈ tasksOf (elems p g) 0 args, Shown s s x := by
      rintro ⟨q,o,sl⟩ i
      rcases judged given _ i with ⟨root,flag,d,decl⟩ | ⟨a,t,types',suit,flag,ready⟩
      · dsimp only at root flag decl
        subst flag
        have lt : q.localId < s.locals.length := by rw [models.size]; exact (List.getElem?_eq_some_iff.mp decl).choose
        refine Sees.own (.node ?_ (by rw [root]; rfl) (List.getElem?_eq_getElem lt) (by rw [root]; exact .here))
        simp [partly,root,cut]
      · dsimp only at types' flag ready
        subst flag
        exact (types q t a types' suit ready).1
    have sep : (tasksOf (elems p g) 0 args).Pairwise (Clear s) := by
      have both := split.and apart.each
      rw [← tasksOfUses (e := elems p g) (k := 0),List.pairwise_map] at both
      refine both.imp_of_mem fun {x y} i j both own same => ?_
      have hit : clash (x.1,x.2.1) (y.1,y.2.1) = true := by simp only [clash,same,decide_true,Bool.true_and]; exact own
      obtain ⟨d,here⟩ := Option.isSome_iff_exists.mp (both.1 hit)
      exact farOf (shown x i) (shown y j) same here fun c eq => both.2 hit c (by rw [here,eq])
    obtain ⟨vs,looks,back,t,lent,models,looks',back',eq,_,types,saw,sep,own⟩ :=
      lentPlaces models given shown (fun q t a' h1 h2 h3 => (types q t a' h1 h2 h3).2) free sep
    refine ⟨vs,looks,back,t,lent,?_,looks',back',fun i v d here decl => types i v d here (by simpa using decl),
      shaped ty models,?_⟩
    · refine List.all_eq_true.mpr fun ⟨j,q⟩ inside => ?_
      cases q with
      | none => rfl
      | some q =>
        obtain ⟨i,v,rfl,here,live,sees⟩ := saw j q inside
        simp only [decide_eq_true_eq,viewsAt sees live]
        rw [← here,Nat.zero_add]
    · intro outs ⟨keys,fine⟩
      refine refilled (pre := st) (S := sizes vs) models home (by rw [keys,eq,List.map_map]; rfl) sep (fun x i => ?_)
        (fun i j q t' x here there => ?_) fun j q t' i => ?_
      · obtain ⟨n,q,t'⟩ := x
        have mine := (own _ _ _ i).1
        refine ⟨?_,fun ⟨n',r,t2⟩ j => free _ mine rfl _ (own _ _ _ j).1⟩
        obtain ⟨a,inside,here⟩ := List.mem_flatMap.mp (toUse mine)
        exact far _ (List.mem_flatMap.mpr ⟨a,inside,claimedUses here rfl⟩)
      · obtain ⟨_,_,⟨d,decl,rfl⟩,_⟩ := own j q t' (List.mem_of_getElem? here)
        exact fine i j (some q) x d (by rw [eq,List.getElem?_map,here]; rfl) there decl
      · obtain ⟨_,types,_,i,v,rfl,here,sees⟩ := own j q t' i
        exact ⟨types,v,by simp [sizes,here],sees⟩

theorem placesLend : Lends places Sound := placesWithLend false

/-- Whether an operation has a precondition. -/
def demands : HeapOp → Bool
  | .VecPush | .VecInsert | .VecRemove | .VecSwapRemove | .VecExtendFromSlice | .SliceSwap => true
  | _ => false

theorem undemanding {op : HeapOp} {vs : List Value} (none : demands op = false) : permits op vs = true := by
  cases op <;> simp [demands] at none <;> simp [permits]

/-- Loans of whole locals and of parts that no index separates, and only
    operations without a precondition. -/
def sureWith (constants : Bool) : Rule := fun p f st g args => do
  guard ((duties args).isEmpty ∧ !(opOf g).any demands)
  placesWith constants p f st g args

abbrev sure : Rule := sureWith false

/-- Then nothing is left to prove. -/
theorem sureWithLend (constants : Bool) : Lends (sureWith constants) fun _ _ _ _ _ => True where
  asks := by
    intro p f g st u s args _ ok _ op vs looks back t is _
    simp only [sureWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,⟨_,free⟩,_⟩ := ok
    exact undemanding (by simpa [is] using free)
  ok := by
    intro p f g st u s args ty own models sig ok far _
    simp only [sureWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,List.isEmpty_iff] at ok
    obtain ⟨_,⟨none,free⟩,ok⟩ := ok
    exact (placesWithLend constants).ok ty own models sig ok far ⟨fun c inside => (by rw [none] at inside; cases inside),
      fun op vs looks back t is _ => undemanding (by simpa [is] using free)⟩

theorem sureLend : Lends sure fun _ _ _ _ _ => True := sureWithLend false

/-- Calls with values and loans of places, from package bytes. The obligation
    is about every call that a run reaches. -/
theorem placesFromBytes {bytes : List UInt8} {fid n : Nat} {args : List Value} {b : Budget} {code : Block}
    (read : decode bytes = some p) (ok : accepts places p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args)
    (side : ∀ c m, Begins p fid args b f c m → Obliged Sound p f b c (boot f fid m b)) :
    (∃ out, entry bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entry bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytes read placesLend ok index body good side

/-- The same without an obligation. -/
theorem sureFromBytes {bytes : List UInt8} {fid n : Nat} {args : List Value} {b : Budget} {code : Block}
    (read : decode bytes = some p) (ok : accepts sure p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entry bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytes read sureLend ok index body good fun _ _ _ => noDuty

#print axioms placesWithLend
#print axioms sureWithLend
#print axioms placesLend
#print axioms dueIff
#print axioms sureLend
#print axioms placesFromBytes
#print axioms sureFromBytes
end Makoto.S1.Raw.Full.Calls
