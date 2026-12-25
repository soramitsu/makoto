import DataCallSafe

/-! Where two loans of one local part, and what a write through one of them
    leaves alone. A loan of one place uses the paths at and below one path. A
    loan of elements uses the paths of these elements, and it needs the array
    around them to stay. Whether two index locals or two ranges are apart is
    not decided here. It is the obligation `Disjoint`, which mentions only the
    store before the call. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! The obligation. -/

/-- One claim about index locals: two indices differ, an index is outside a
    range, or one of two ranges is empty or ends before the other starts. -/
inductive Claim where
  | differ (i j : Nat)
  | outside (i lo hi : Nat)
  | between (lo hi lo' hi' : Nat)
  deriving DecidableEq, Repr

def Claim.Holds (s : Store) : Claim → Prop
  | .differ i j => s.nat i ≠ s.nat j
  | .outside i lo hi => ∀ n a b, s.nat i = some n → s.nat lo = some a → s.nat hi = some b → n < a ∨ b ≤ n
  | .between lo hi lo' hi' => ∀ a b c d, s.nat lo = some a → s.nat hi = some b → s.nat lo' = some c →
      s.nat hi' = some d → a = b ∨ c = d ∨ b ≤ c ∨ d ≤ a

/-- The claim as a test. -/
def Claim.test (s : Store) : Claim → Bool
  | .differ i j => decide (s.nat i ≠ s.nat j)
  | .outside i lo hi => (s.nat i).all fun n => (s.nat lo).all fun a => (s.nat hi).all fun b => decide (n < a ∨ b ≤ n)
  | .between lo hi lo' hi' => (s.nat lo).all fun a => (s.nat hi).all fun b => (s.nat lo').all fun c =>
      (s.nat hi').all fun d => decide (a = b ∨ c = d ∨ b ≤ c ∨ d ≤ a)

theorem Claim.tested {s : Store} {c : Claim} : c.test s = true ↔ c.Holds s := by
  cases c with
  | differ => simp [test,Holds]
  | outside =>
    simp only [test,Holds,Option.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h n a b x y z => h n x a y b z,fun h n x a y b z => h n a b x y z⟩
  | between =>
    simp only [test,Holds,Option.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h a b c d x y z w => h a x b y c z d w,fun h a x b y c z d w => h a b c d x y z w⟩

/-- Where two paths part. `none` means that one contains the other. With
    `some (some c)` they are apart if the claim `c` holds. With `some none`
    they are always apart. -/
def fork : List Proj → List Proj → Option (Option Claim)
  | .Field i::a,.Field j::b => if i = j then fork a b else some none
  | .Variant k::a,.Variant e::b => if k = e then fork a b else some none
  | .Deref::a,.Deref::b => fork a b
  | .Index i::a,.Index j::b => if i = j then fork a b else some (some (.differ i j))
  | .Index i::_,.Range lo hi::_ | .Range lo hi::_,.Index i::_ => some (some (.outside i lo hi))
  | .Range lo hi::_,.Range lo' hi'::_ => if lo = lo' ∧ hi = hi' then none else some (some (.between lo hi lo' hi'))
  | _,_ => none

/-- The places that an argument uses, and whether it needs them for itself. -/
def uses : Arg → List (Place × Bool)
  | .Value (.Copy l) => [(⟨l,[]⟩,false)]
  | .Value (.Move l) => [(⟨l,[]⟩,true)]
  | .Shared q => [(q,false)]
  | .Mut q => [(q,true)]
  | _ => []

def clash (x y : Place × Bool) : Bool := decide (x.1.localId = y.1.localId) && (x.2 || y.2)

/-- No place of an argument contains one that another argument has for itself,
    and none reads its index from such a local. -/
def settled (args : List Arg) : Bool :=
  let all := args.flatMap uses
  decide (all.Pairwise fun x y => clash x y = true → (fork x.1.proj y.1.proj).isSome = true) &&
  all.all fun x => !x.2 || all.all fun y => !mentions x.1.localId y.1.proj

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::xs => xs.map (x,·) ++ pairs xs

/-- The claims at which two arguments part, in argument order. These are the
    claims that Ukehi emits for the call. -/
def duties (args : List Arg) : List Claim :=
  (pairs (args.flatMap uses)).filterMap fun (x,y) => if clash x y then (fork x.1.proj y.1.proj).join else none

/-- The proof obligation of a call. -/
def Disjoint (s : Store) (args : List Arg) : Prop := ∀ c ∈ duties args, c.Holds s

/-- Whether the obligation holds, as a test. -/
def owed (s : Store) (args : List Arg) : Bool := (duties args).all (Claim.test s)

theorem owedIff {s : Store} {args : List Arg} : owed s args = true ↔ Disjoint s args := by
  simp only [owed,List.all_eq_true,Claim.tested,Disjoint]

theorem pairsAll {α : Type} {P : α → α → Prop} {xs : List α} : (∀ e ∈ pairs xs, P e.1 e.2) ↔ xs.Pairwise P := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [List.pairwise_cons,← ih]
    simp only [pairs,List.mem_append,List.mem_map]
    exact ⟨fun h => ⟨fun y i => h (x,y) (.inl ⟨y,i,rfl⟩),fun e i => h e (.inr i)⟩,
      fun h e i => i.elim (fun ⟨y,i,eq⟩ => eq ▸ h.1 y i) (h.2 e)⟩

theorem Disjoint.each {s : Store} {args : List Arg} (h : Disjoint s args) :
    (args.flatMap uses).Pairwise fun x y => clash x y = true →
      ∀ c, fork x.1.proj y.1.proj = some (some c) → c.Holds s :=
  pairsAll.mp fun e inside hit c eq => h c (List.mem_filterMap.mpr ⟨e,inside,by simp [hit,eq]⟩)

variable {s t : Store} {root i n k : Nat} {c : Kind} {acc pi rho path : List Nat} {v w x y new : Value}
variable {one two : List Proj} {d : Option Claim} {q r : Place} {slice : Bool} {W : List Nat → Prop}

/-! Paths that part. -/

theorem atField {j : Nat} (go : Opens s root acc c n [.Field j] i) : i = j := by
  unfold Opens at go; split at go <;> simp_all

theorem atDeref (go : Opens s root acc c n [.Deref] i) : i = 0 := by
  unfold Opens at go; split at go <;> simp_all

theorem atVariant {e j : Nat} (go : Opens s root acc c n [.Variant e,.Field j] i) :
    i = j ∧ tagOf (.node c (List.replicate n empty)) = some e := by
  unfold Opens at go; split at go <;> simp_all [tagOf]

theorem parted (go : Walk s root acc v one pi x) (other : Walk s root acc v two rho y) (split : fork one two = some d)
    (far : ∀ c, d = some c → c.Holds s) : ¬ pi <+: rho ∧ ¬ rho <+: pi := by
  induction go generalizing two rho y with
  | here => simp [fork] at split
  | step opens child rest ih =>
    rename_i acc c n q' i z r' pi x
    cases other with
    | here => rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [fork] at split
    | step opens' child' rest' =>
      rename_i q'' i' z' r'' rho
      have same : i = i' → fork r' r'' = some d → ¬ i::pi <+: i'::rho ∧ ¬ i'::rho <+: i::pi := by
        rintro rfl split
        rw [child] at child'; cases child'
        have := ih rest' split
        simpa [List.cons_prefix_cons] using this
      have other : i ≠ i' → ¬ i::pi <+: i'::rho ∧ ¬ i'::rho <+: i::pi := fun ne =>
        ⟨fun le => ne (List.cons_prefix_cons.mp le).1,fun le => ne (List.cons_prefix_cons.mp le).1.symm⟩
      rcases chunk opens with ⟨a,rfl⟩ | rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;>
        rcases chunk opens' with ⟨a',rfl⟩ | rfl | ⟨a',rfl⟩ | ⟨a',b',rfl⟩ | ⟨a',b',rfl⟩ <;>
        simp only [List.cons_append,List.nil_append,fork,reduceCtorEq] at split
      · have e := atField opens
        have e' := atField opens'
        split at split
        · exact same (by omega) split
        · exact other (by omega)
      · have e := atDeref opens
        have e' := atDeref opens'
        exact same (by omega) split
      · have e := (opensRow.mp opens).2.1
        have e' := (opensRow.mp opens').2.1
        split at split
        · rename_i eq; subst eq
          exact same (by rw [e] at e'; exact Option.some.inj e') split
        · cases split
          exact other fun eq => far _ rfl (by rw [e,e',eq])
      · -- An index and a range.
        have e := (opensRow.mp opens).2.1
        obtain ⟨_,lo,hi,e1,e2,_,_,low,high,_⟩ := opensRange.mp opens'
        cases split
        refine other fun eq => ?_
        have := far _ rfl _ _ _ e e1 e2
        omega
      · obtain ⟨rfl,tag⟩ := atVariant opens
        obtain ⟨rfl,tag'⟩ := atVariant opens'
        rw [tag] at tag'; cases tag'
        simp only [↓reduceIte] at split
        split at split
        · rename_i eq; exact same eq split
        · rename_i ne; exact other ne
      · obtain ⟨_,lo,hi,e1,e2,_,_,low,high,_⟩ := opensRange.mp opens
        have e := (opensRow.mp opens').2.1
        cases split
        refine other fun eq => ?_
        have := far _ rfl _ _ _ e e1 e2
        omega
      · obtain ⟨_,lo,hi,e1,e2,_,_,low,high,_⟩ := opensRange.mp opens
        obtain ⟨_,lo',hi',e1',e2',_,_,low',high',_⟩ := opensRange.mp opens'
        split at split <;> try contradiction
        cases split
        refine other fun eq => ?_
        have := far _ rfl _ _ _ _ e1 e2 e1' e2'
        omega

/-- A path that parts from a range parts from the array around it, or it goes
    into this array. -/
theorem forkStem {a b : List Proj} {lo hi : Nat} (split : fork a (b ++ [.Range lo hi]) = some d) :
    fork a b = some d ∨ ∃ rest, rest ≠ [] ∧ a = b ++ rest := by
  induction b generalizing a with
  | nil =>
    refine .inr ⟨a,?_,rfl⟩
    rintro rfl; simp [fork] at split
  | cons z b ih =>
    cases a with
    | nil => cases z <;> simp [fork] at split
    | cons y a =>
      cases y <;> cases z <;> simp only [List.cons_append,fork,reduceCtorEq] at split ⊢ <;>
        first
        | exact .inl split
        | (rcases ih split with h | ⟨r,no,rfl⟩
           · exact .inl h
           · exact .inr ⟨r,no,rfl⟩)
        | (split at split
           · rename_i eq
             subst eq
             rcases ih split with h | ⟨r,no,rfl⟩
             · exact .inl (by simpa using h)
             · exact .inr ⟨r,no,rfl⟩
           · rename_i no
             exact .inl (by simpa [no] using split))
        | (split at split
           · contradiction
           · rename_i no
             exact .inl (by simpa [no] using split))

theorem forkStem' {a b : List Proj} {lo hi : Nat} (split : fork (a ++ [.Range lo hi]) b = some d) :
    fork a b = some d ∨ ∃ rest, rest ≠ [] ∧ b = a ++ rest := by
  induction a generalizing b with
  | nil =>
    refine .inr ⟨b,?_,rfl⟩
    rintro rfl; simp [fork] at split
  | cons z a ih =>
    cases b with
    | nil => cases z <;> simp [fork] at split
    | cons y b =>
      cases y <;> cases z <;> simp only [List.cons_append,fork,reduceCtorEq] at split ⊢ <;>
        first
        | exact .inl split
        | (rcases ih split with h | ⟨r,no,rfl⟩
           · exact .inl h
           · exact .inr ⟨r,no,rfl⟩)
        | (split at split
           · rename_i eq
             subst eq
             rcases ih split with h | ⟨r,no,rfl⟩
             · exact .inl (by simpa using h)
             · exact .inr ⟨r,no,rfl⟩
           · rename_i no
             exact .inl (by simpa [no] using split))
        | (split at split
           · contradiction
           · rename_i no
             exact .inl (by simpa [no] using split))

/-! What an access uses. -/

/-- A path that must stay, and the paths at which values move. -/
abbrev Zone := List Nat × (List Nat → Prop)

/-- An access to a place, or to elements of an array, shows a value. -/
inductive Sees (s : Store) (q : Place) (slice : Bool) : Zone → Value → Prop
  | node {v x : Value} {pi : List Nat} : partly q slice = false → solo q.proj = true →
      s.locals[q.localId]? = some v → Walk s q.localId [] v q.proj pi x → Sees s q slice (pi,(· = pi)) x
  | row {w : Row} : partly q slice = true → rowAt s q = some w → Sees s q slice (w.path,Elems w.path w.lo w.hi) w.value

/-- The zone of an access, as a function. -/
def zone (s : Store) (q : Place) (slice : Bool) : Zone :=
  if partly q slice then ((rowAt s q).map fun w => (w.path,Elems w.path w.lo w.hi)).getD ([],fun _ => True)
  else ((locate s q).map fun e => (e.2.1,(· = e.2.1))).getD ([],fun _ => True)

/-- The value that an access shows. -/
def glance (s : Store) (q : Place) (slice : Bool) : Value :=
  if partly q slice then ((rowAt s q).map Row.value).getD empty else ((locate s q).map (·.2.2)).getD empty

variable {z z' : Zone}

theorem locatedOf (one : solo q.proj = true) (at' : s.locals[q.localId]? = some v)
    (go : Walk s q.localId [] v q.proj pi x) : locate s q = some (v,pi,x) := by
  simp [locate,at',resolves go one,reads go]

theorem Sees.same (h : Sees s q slice z x) : zone s q slice = z ∧ glance s q slice = x := by
  cases h with
  | node part one at' go => simp [zone,glance,part,locatedOf one at' go]
  | row part found => simp [zone,glance,part,found]

/-- An access has the zone of its place. -/
theorem Sees.own (h : Sees s q slice z x) : Sees s q slice (zone s q slice) (glance s q slice) := by
  rw [h.same.1,h.same.2]; exact h

theorem Sees.trail (h : Sees s q slice z x) : ∃ v, s.locals[q.localId]? = some v ∧
    (∀ rho, z.2 rho → ∃ r y, Walk s q.localId [] v q.proj r y ∧ r <+: rho) ∧
    ∃ base y, Walk s q.localId [] v base z.1 y ∧ (q.proj = base ∨ ∃ lo hi, q.proj = base ++ [.Range lo hi]) := by
  cases h with
  | node part one at' go =>
    exact ⟨_,at',fun rho eq => ⟨_,_,go,by rw [show rho = _ from eq]; exact List.prefix_refl _⟩,_,_,go,.inl rfl⟩
  | @row w part found =>
    have sp := spans found
    refine ⟨w.root,(rowed found).1,?_,?_⟩
    · rintro rho ⟨i,low,high,rfl⟩
      exact sp.reach i low high
    · unfold rowAt at found
      split at found <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
      · obtain ⟨⟨root,path,x⟩,found,_,_,rfl⟩ := found
        exact ⟨_,_,locatedWalk found,.inl rfl⟩
      · rename_i base lo hi eq
        obtain ⟨⟨root,path,x⟩,found,_,_,_,_,_,_,_,_,rfl⟩ := found
        exact ⟨base,_,locatedWalk found,.inr ⟨lo,hi,cutEq eq⟩⟩

/-- Values that move at `W` leave an access with this zone alone. -/
def Far (W : List Nat → Prop) (z : Zone) : Prop := ∀ rho, W rho →
  ¬ rho <+: z.1 ∧ ∀ sigma, z.2 sigma → ¬ rho <+: sigma ∧ ¬ sigma <+: rho

theorem crossing {a b c e : List Nat} (one : a <+: c) (two : b <+: e) (hit : c <+: e ∨ e <+: c) : a <+: b ∨ b <+: a := by
  rcases hit with hit | hit
  · exact List.prefix_or_prefix_of_prefix (one.trans hit) two
  · exact List.prefix_or_prefix_of_prefix one (two.trans hit)

/-- Two accesses that part are apart. -/
theorem farOf {slice' : Bool} (one : Sees s q slice z x) (two : Sees s r slice' z' y) (eq : q.localId = r.localId)
    (split : fork q.proj r.proj = some d) (far : ∀ c, d = some c → c.Holds s) : Far z.2 z' ∧ Far z'.2 z := by
  obtain ⟨v,at1,way1,base1,y1,stem1,shape1⟩ := one.trail
  obtain ⟨v',at2,way2,base2,y2,stem2,shape2⟩ := two.trail
  rw [← eq] at at2 way2 stem2
  rw [at1] at at2; cases at2
  have apart : ∀ rho sigma, z.2 rho → z'.2 sigma → ¬ (rho <+: sigma ∨ sigma <+: rho) := by
    intro rho sigma a b hit
    obtain ⟨r1,_,go1,le1⟩ := way1 rho a
    obtain ⟨r2,_,go2,le2⟩ := way2 sigma b
    have := parted go1 go2 split far
    exact (crossing le1 le2 hit).elim this.1 this.2
  refine ⟨fun rho a => ⟨fun le => ?_,fun sigma b => ⟨fun h => apart _ _ a b (.inl h),fun h => apart _ _ a b (.inr h)⟩⟩,
    fun sigma b => ⟨fun le => ?_,fun rho a => ⟨fun h => apart _ _ a b (.inr h),fun h => apart _ _ a b (.inl h)⟩⟩⟩
  · obtain ⟨r1,_,go1,le1⟩ := way1 rho a
    rcases shape2 with shape | ⟨lo,hi,shape⟩
    · rw [← shape] at stem2
      exact (parted go1 stem2 split far).1 (le1.trans le)
    · rw [shape] at split
      rcases forkStem split with split | ⟨rest,no,shape⟩
      · exact (parted go1 stem2 split far).1 (le1.trans le)
      · have len := (le1.trans le).length_le
        have fine := alignedWalk go1
        rw [shape,alignedAppend (alignedWalk stem2)] at fine
        have := deepPos fine no
        rw [deepWalk go1,deepWalk stem2,shape,deepAppend] at len
        omega
  · obtain ⟨r2,_,go2,le2⟩ := way2 sigma b
    rcases shape1 with shape | ⟨lo,hi,shape⟩
    · rw [← shape] at stem1
      exact (parted stem1 go2 split far).2 (le2.trans le)
    · rw [shape] at split
      rcases forkStem' split with split | ⟨rest,no,shape⟩
      · exact (parted stem1 go2 split far).2 (le2.trans le)
      · have len := (le2.trans le).length_le
        have fine := alignedWalk go2
        rw [shape,alignedAppend (alignedWalk stem1)] at fine
        have := deepPos fine no
        rw [deepWalk go2,deepWalk stem1,shape,deepAppend] at len
        omega

/-! What stays when values move elsewhere. -/

/-- Values moved at the paths `W` of the local of `r`. -/
structure Put (s t : Store) (r : Place) (W : List Nat → Prop) : Prop where
  ok : ∃ v w, s.locals[r.localId]? = some v ∧ Edit W v w ∧ s.replace r.localId w = some t

theorem sameTree : ∀ (v w : Value), (∀ pi, look pi v = look pi w) → v = w
  | .node k xs,.node k' ys,all => by
    have top := all []
    simp only [look,get,Option.map_some,Value.kind,Value.children,Option.some.injEq,Prod.mk.injEq] at top
    obtain ⟨rfl,len⟩ := top
    congr 1
    refine List.ext_getElem len fun i h1 h2 => ?_
    have member : xs[i] ∈ xs := List.getElem_mem h1
    refine sameTree xs[i] ys[i] fun pi => ?_
    have := all (i::pi)
    simpa [look,get,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] using this

/-- Below a path that no write meets nothing changes. -/
theorem sameBelow (edit : Edit W v w) (out : ∀ rho, W rho → ¬ rho <+: pi ∧ ¬ pi <+: rho) (seen : get pi v = some x)
    (seen' : get pi w = some y) : x = y := by
  refine sameTree x y fun sigma => ?_
  have := edit (pi ++ sigma) fun ⟨rho,inside,le⟩ => by
    rcases List.prefix_or_prefix_of_prefix le (List.prefix_append pi sigma) with a | b
    · exact (out rho inside).1 a
    · exact (out rho inside).2 b
  simpa [look,getAppend,seen,seen'] using this

/-- The array that an access to elements names is found again. -/
theorem rowCarry {w : Row} {root' : Value} (found : rowAt s q = some w) (slot : t.locals[q.localId]? = some root')
    (same : ∀ d, mentions d q.proj = true → Agree s t d) (edit : Edit W w.root root') (stem : ¬Under W w.path) :
    ∃ w', rowAt t q = some w' ∧ w'.root = root' ∧ w'.path = w.path ∧ w'.kind = w.kind ∧ w'.lo = w.lo ∧
      w'.hi = w.hi ∧ w'.elems.length = w.elems.length := by
  have out : ∀ rho, W rho → rho <+: w.path → rho = w.path := fun rho inside le => absurd ⟨rho,inside,le⟩ stem
  unfold rowAt at found ⊢
  split at found <;> rename_i whole <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,allowed] at found ⊢
  · obtain ⟨⟨root,path,x⟩,found,_,isRow,rfl⟩ := found
    have go := locatedWalk found
    obtain ⟨y,walk⟩ := crossed edit go out
    obtain ⟨y',seen,kind,len⟩ := alike (edit _ stem) (reads go)
    rw [reads walk] at seen; cases seen
    exact ⟨_,⟨_,locatedOf (locatedSingle found) slot (carried walk same),(),by rw [kind]; exact isRow,rfl⟩,
      rfl,rfl,kind,rfl,len,len⟩
  · rename_i base lo hi
    obtain ⟨⟨root,path,x⟩,found,_,isRow,a,first,b,second,_,⟨t1,t2,fit⟩,rfl⟩ := found
    have go := locatedWalk found
    have shape := cutEq whole
    have low := same lo (by rw [shape]; simp [mentions])
    have high := same hi (by rw [shape]; simp [mentions])
    have same : ∀ d, mentions d base = true → Agree s t d := fun d hit => same d (by
      rw [shape]; simp only [mentions,List.any_append,Bool.or_eq_true]; exact .inl hit)
    obtain ⟨y,walk⟩ := crossed edit go out
    obtain ⟨y',seen,kind,len⟩ := alike (edit _ stem) (reads go)
    rw [reads walk] at seen; cases seen
    refine ⟨_,⟨_,locatedOf (q := ⟨q.localId,base⟩) (locatedSingle found) slot (carried walk same),(),by rw [kind]; exact isRow,
      a,low.1 ▸ first,b,high.1 ▸ second,(),⟨?_,?_,?_⟩,rfl⟩,rfl,rfl,kind,rfl,rfl,len⟩
    · dsimp only; rw [len]; exact (low.2 _ rfl).mp t1
    · dsimp only; rw [len]; exact (high.2 _ rfl).mp t2
    · dsimp only; rw [len]; exact fit

/-- An access sees the same value after a write that is apart from it. -/
theorem Sees.put (put : Put s t r W) (free : mentions r.localId q.proj = false)
    (far : r.localId = q.localId → Far W z) (sees : Sees s q slice z x) : Sees t q slice z x := by
  obtain ⟨v,w,at',edit,store⟩ := put
  have same := agreeAll store free
  by_cases eq : r.localId = q.localId
  · have far := far eq
    rw [eq] at at'
    have slot := slotEq store
    rw [eq] at slot
    cases sees with
    | @node v' x pi part one there go =>
      rw [at'] at there; cases there
      have out : ∀ rho, W rho → ¬ rho <+: pi ∧ ¬ pi <+: rho := fun rho inside => (far rho inside).2 pi rfl
      obtain ⟨y,walk⟩ := crossed edit go fun rho inside le => absurd le (out rho inside).1
      have := sameBelow edit out (reads go) (reads walk)
      subst this
      exact .node part one slot (carried walk same)
    | @row e part found =>
      obtain ⟨there,seen,isRow,low,high⟩ := rowed found
      rw [at'] at there; cases there
      have stem : ¬Under W e.path := fun ⟨rho,inside,le⟩ => (far rho inside).1 le
      obtain ⟨e',found',root,path,kind,lo,hi,len⟩ := rowCarry found slot same edit stem
      obtain ⟨_,seen',_,_,_⟩ := rowed found'
      rw [root,path] at seen'
      have value : e'.value = e.value := by
        simp only [Row.value,lo,hi]
        congr 1
        refine List.ext_getElem? fun j => ?_
        rw [List.getElem?_drop,List.getElem?_drop,List.getElem?_take,List.getElem?_take]
        split
        · rename_i lt
          have h1 : e.lo + j < e.elems.length := by omega
          have h2 : e.lo + j < e'.elems.length := by omega
          rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
          congr 1
          refine (sameBelow (pi := e.path ++ [e.lo + j]) edit (fun rho inside => (far rho inside).2 _ ⟨e.lo + j,by omega,lt,rfl⟩) ?_ ?_).symm
          · rw [getAppend,seen]; simp [get,List.getElem?_eq_getElem h1]
          · rw [getAppend,seen']; simp [get,List.getElem?_eq_getElem h2]
        · rfl
      have := Sees.row (slice := slice) part found'
      rw [path,lo,hi,value] at this
      exact this
  · have slot := slotNe store (Ne.symm eq)
    cases sees with
    | node part one there go => exact .node part one (by rw [slot]; exact there) (carried go same)
    | @row e part found =>
      have there := (rowed found).1
      have eq' : rowAt t q = some e := by
        obtain ⟨e',found',root,path,kind,lo,hi,len⟩ := rowCarry (W := fun _ => False) (root' := e.root) found
          (by rw [slot]; exact there) same (fun _ _ => rfl) (by rintro ⟨_,no,_⟩; exact no)
        have seen := (rowed found).2.1
        have seen' := (rowed found').2.1
        rw [root,path,seen] at seen'
        simp only [Option.some.injEq,Value.node.injEq] at seen'
        rw [found']
        cases e; cases e'
        simp_all
      exact .row part eq'

/-- A write that does not replace the whole slot keeps its size. -/
theorem Put.stays {l : Nat} (put : Put s t r W) (part : r.localId = l → ¬ W []) : Stays l s t := by
  obtain ⟨v,w,at',edit,store⟩ := put
  refine putStays store fun eq => .inr ⟨v,by rw [← eq]; exact at',?_⟩
  have := edit [] fun ⟨rho,inside,le⟩ => part eq (by rw [List.prefix_nil.mp le] at inside; exact inside)
  simpa [look,get] using this

#print axioms owedIff
#print axioms farOf
#print axioms Sees.put
end Makoto.S1.Raw.Full.Calls
