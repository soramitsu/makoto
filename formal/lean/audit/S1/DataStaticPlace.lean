import DataStaticType

/-! Places in a store: how a path depends on its projections, on index
    locals and on the nodes it passes, and what a write at one path can
    change at another. Two places may overlap when their steps agree up to
    the values of index locals. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s t : Store} {root i j n k' : Nat} {k : Kind} {q a b r : List Proj}
variable {acc out pi rho path : List Nat} {v w x y new : Value}

theorem guarded {P : Prop} [Decidable P] {u : Unit} : (guard P : Option Unit) = some u ↔ P := by
  by_cases h : P <;> simp [guard,h]

/-- One complete step through a node. It depends on the label and the number
    of children, on index locals and on the recorded checks. A range steps to
    each of its elements. -/
def Opens (s : Store) (root : Nat) (acc : List Nat) : Kind → Nat → List Proj → Nat → Prop
  | .record _,_,[.Field j],i => i = j
  | .box _,1,[.Deref],i => i = 0
  | .variant _ e,_,[.Variant k,.Field j],i => e = k ∧ i = j
  | .some,1,[.Variant k,.Field j],i => k = 1 ∧ j = 0 ∧ i = 0
  | k,n,[.Index d],i => k.row = true ∧ s.nat d = some i ∧ Data.Ticket.mk root acc d n i ∈ s.tickets
  | k,n,[.Range lo hi],i => k.row = true ∧ ∃ a b, s.nat lo = some a ∧ s.nat hi = some b ∧
      Data.Ticket.mk root acc lo n a ∈ s.tickets ∧ Data.Ticket.mk root acc hi n b ∈ s.tickets ∧
      a ≤ i ∧ i < b ∧ b ≤ n
  | _,_,_,_ => False

theorem opensRow {d : Nat} : Opens s root acc k n [.Index d] i ↔
    k.row = true ∧ s.nat d = some i ∧ Data.Ticket.mk root acc d n i ∈ s.tickets := by
  unfold Opens
  split <;> simp_all

theorem opensRange {lo hi : Nat} : Opens s root acc k n [.Range lo hi] i ↔
    k.row = true ∧ ∃ a b, s.nat lo = some a ∧ s.nat hi = some b ∧
      Data.Ticket.mk root acc lo n a ∈ s.tickets ∧ Data.Ticket.mk root acc hi n b ∈ s.tickets ∧
      a ≤ i ∧ i < b ∧ b ≤ n := by
  unfold Opens
  split <;> simp_all

/-- No step is a range. Such a place names one node. -/
def solo (q : List Proj) : Bool := q.all fun
  | .Range _ _ => false
  | _ => true

theorem singleCut (one : solo q = true) : cut q = none := by
  fun_induction cut q <;> simp_all [solo]

inductive Walk (s : Store) (root : Nat) : List Nat → Value → List Proj → List Nat → Value → Prop where
  | here {acc : List Nat} {v : Value} : Walk s root acc v [] [] v
  | step {acc : List Nat} {k : Kind} {xs : List Value} {q : List Proj} {i : Nat} {c : Value}
      {r : List Proj} {pi : List Nat} {x : Value} (opens : Opens s root acc k xs.length q i)
      (child : xs[i]? = some c) (rest : Walk s root (acc ++ [i]) c r pi x) :
      Walk s root acc (.node k xs) (q ++ r) (i::pi) x

theorem walks (ok : resolve s root q acc v = some out) :
    ∃ pi x, out = acc ++ pi ∧ Walk s root acc v q pi x := by
  fun_induction resolve s root q acc v generalizing out
  case case1 => cases ok; exact ⟨[],_,by simp,.here⟩
  case case2 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨c,child,ok⟩ := ok
    obtain ⟨pi,x,rfl,rest⟩ := ih c ok
    exact ⟨_,x,by simp,.step (q := [_]) rfl child rest⟩
  case case3 ih =>
    obtain ⟨pi,x,rfl,rest⟩ := ih ok
    exact ⟨_,x,by simp,.step (q := [_]) rfl rfl rest⟩
  case case4 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨_,row,i,seen,_,ticket,c,child,ok⟩ := ok
    obtain ⟨pi,x,rfl,rest⟩ := ih i c ok
    exact ⟨_,x,by simp,.step (q := [_]) (opensRow.mpr ⟨row,seen,ticket⟩) child rest⟩
  case case5 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨_,same,c,child,ok⟩ := ok
    obtain ⟨pi,x,rfl,rest⟩ := ih c ok
    exact ⟨_,x,by simp,.step (q := [_,_]) ⟨same,rfl⟩ child rest⟩
  case case6 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨_,same,ok⟩ := ok
    obtain ⟨pi,x,rfl,rest⟩ := ih ok
    exact ⟨_,x,by simp,.step (q := [_,_]) ⟨same.1,same.2,rfl⟩ rfl rest⟩
  case case7 => contradiction

theorem opened {xs : List Value} {c : Value} (opens : Opens s root acc k xs.length q i)
    (one : solo q = true) (child : xs[i]? = some c) :
    resolve s root (q ++ r) acc (.node k xs) = resolve s root r (acc ++ [i]) c := by
  unfold Opens at opens
  split at opens
  · subst opens; simp [resolve,child]
  · rename_i one
    subst opens
    match xs,one,child with
    | [_],_,child => cases child; simp [resolve]
  · obtain ⟨rfl,rfl⟩ := opens; simp [resolve,child,guard]
  · rename_i one
    obtain ⟨rfl,rfl,rfl⟩ := opens
    match xs,one,child with
    | [_],_,child => cases child; simp [resolve,guard]
  · simp [resolve,opens.1,opens.2.1,opens.2.2,child,guard]
  · simp [solo] at one
  · contradiction

theorem resolves (go : Walk s root acc v q pi x) (one : solo q = true) :
    resolve s root q acc v = some (acc ++ pi) := by
  induction go with
  | here => simp [resolve]
  | @step _ _ _ q _ _ r _ _ opens child _ ih =>
    have parts : solo q = true ∧ solo r = true := by simpa [solo] using one
    rw [opened opens parts.1 child,ih parts.2]; simp

theorem reads (go : Walk s root acc v q pi x) : get pi v = some x := by
  induction go with
  | here => rfl
  | step _ child _ ih => simpa [get,child] using ih

theorem sameWalk (one : Walk s root acc v q pi x) (two : Walk s root acc v q rho y)
    (alone : solo q = true) : pi = rho ∧ x = y := by
  have eq : pi = rho := by simpa [resolves one alone] using resolves two alone
  subst eq
  exact ⟨rfl,by simpa [reads one] using reads two⟩

theorem joined (one : Walk s root acc v a pi x) (two : Walk s root (acc ++ pi) x b rho y) :
    Walk s root acc v (a ++ b) (pi ++ rho) y := by
  induction one with
  | here => simpa using two
  | step opens child _ ih =>
    rw [List.append_assoc]
    exact .step opens child (ih (by simpa using two))

/-- Every step is complete. A payload step names a variant and a field. -/
def aligned : List Proj → Bool
  | [] => true
  | .Variant _::.Field _::r => aligned r
  | .Variant _::_ => false
  | _::r => aligned r

theorem chunk {i : Nat} {k : Kind} (opens : Opens s root acc k n q i) :
    (∃ j, q = [.Field j]) ∨ q = [.Deref] ∨ (∃ d, q = [.Index d]) ∨ (∃ k j, q = [.Variant k,.Field j]) ∨
      ∃ lo hi, q = [.Range lo hi] := by
  unfold Opens at opens
  split at opens <;> simp_all

theorem divided (whole : aligned a = true) (go : Walk s root acc v (a ++ b) pi x) :
    ∃ rho sigma y, pi = rho ++ sigma ∧ Walk s root acc v a rho y ∧ Walk s root (acc ++ rho) y b sigma x := by
  generalize eq : a ++ b = q at go
  induction go generalizing a with
  | here =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨[],[],_,rfl,.here,by simpa using .here⟩
  | @step acc k xs q i c r pi x opens child rest ih =>
    have cut : a = [] ∨ ∃ a', a = q ++ a' ∧ aligned a' = true ∧ a' ++ b = r := by
      cases a with
      | nil => exact .inl rfl
      | cons z a =>
        right
        rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
        · simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨a,rfl,by simpa [aligned] using whole,rfl⟩
        · simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨a,rfl,by simpa [aligned] using whole,rfl⟩
        · simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨a,rfl,by simpa [aligned] using whole,rfl⟩
        rotate_left
        · simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨a,rfl,by simpa [aligned] using whole,rfl⟩
        · simp at eq
          obtain ⟨rfl,eq⟩ := eq
          cases a with
          | nil => simp [aligned] at whole
          | cons z a => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨a,rfl,by simpa [aligned] using whole,rfl⟩
    rcases cut with rfl | ⟨a',rfl,good,rfl⟩
    · simp at eq
      subst eq
      exact ⟨[],_,_,rfl,.here,by simpa using .step opens child rest⟩
    · obtain ⟨rho,sigma,y,rfl,one,two⟩ := ih good rfl
      exact ⟨i::rho,sigma,y,rfl,.step opens child one,by simpa using two⟩

/-- Whether the memory named by the first place may contain the second. -/
def covers : List Proj → List Proj → Bool
  | [],_ => true
  | _::_,[] => false
  | .Variant k::.Field i::a,.Variant e::.Field j::b => k == e && i == j && covers a b
  | .Field i::a,.Field j::b => i == j && covers a b
  | .Index _::a,.Index _::b | .Index _::a,.Range _ _::b | .Range _ _::a,.Index _::b |
    .Range _ _::a,.Range _ _::b => covers a b
  | .Deref::a,.Deref::b => covers a b
  | _,_ => true

theorem overlap (one : Walk s root acc v a pi x) (two : Walk s root acc v b rho y)
    (below : pi <+: rho) : covers a b = true := by
  induction one generalizing b rho with
  | here => simp [covers]
  | @step acc k xs q i c r pi x opens child rest ih =>
    cases two with
    | here => simp at below
    | @step _ _ _ q' i' c' r' pi' _ opens' child' rest' =>
      obtain ⟨rfl,below⟩ := List.cons_prefix_cons.mp below
      rw [child] at child'
      cases child'
      have next := ih rest' (by simpa using below)
      unfold Opens at opens opens'
      split at opens <;> simp_all [covers]
      all_goals split at opens' <;> simp_all [covers]

/-- The number of nodes a place descends through. -/
def deep : List Proj → Nat
  | [] => 0
  | .Variant _::r => deep r
  | _::r => deep r + 1

theorem deepWalk (go : Walk s root acc v q pi x) : pi.length = deep q := by
  induction go with
  | here => rfl
  | step opens _ _ ih =>
    rcases chunk opens with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [deep,ih]

/-! Index locals. -/

def mentions (l : Nat) (q : List Proj) : Bool := q.any fun
  | .Index i => i == l
  | .Range i j => i == l || j == l
  | _ => false

/-- The two stores agree on an index local and on its checks. -/
def Agree (s t : Store) (d : Nat) : Prop :=
  s.nat d = t.nat d ∧ ∀ r : Ticket, r.dst = d → (r ∈ s.tickets ↔ r ∈ t.tickets)

theorem stable (opens : Opens s root acc k n q i) (same : ∀ d, mentions d q = true → Agree s t d) :
    Opens t root acc k n q i := by
  unfold Opens at opens
  split at opens
  case h_5 d =>
    obtain ⟨val,ticket⟩ := same d (by simp [mentions])
    exact opensRow.mpr ⟨opens.1,val ▸ opens.2.1,(ticket _ rfl).mp opens.2.2⟩
  case h_6 lo hi =>
    obtain ⟨val,ticket⟩ := same lo (by simp [mentions])
    obtain ⟨val',ticket'⟩ := same hi (by simp [mentions])
    obtain ⟨row,a,b,one,two,three,four,rest⟩ := opens
    exact opensRange.mpr ⟨row,a,b,val ▸ one,val' ▸ two,(ticket _ rfl).mp three,(ticket' _ rfl).mp four,rest⟩
  all_goals first | contradiction | exact opens

theorem carried (go : Walk s root acc v q pi x) (same : ∀ d, mentions d q = true → Agree s t d) :
    Walk t root acc v q pi x := by
  induction go with
  | here => exact .here
  | @step acc k xs q i c r pi x opens child rest ih =>
    exact .step (stable opens fun d hit => same d (by simp [mentions] at hit ⊢; exact .inl hit)) child
      (ih fun d hit => same d (by simp [mentions] at hit ⊢; exact .inr hit))

/-- The coordinates that the projections denote, without looking at a value. -/
def route (s : Store) : List Proj → Option (List Nat)
  | [] => some []
  | .Variant _::.Field i::r => (route s r).map (i::·)
  | .Field i::r => (route s r).map (i::·)
  | .Deref::r => (route s r).map (0::·)
  | .Index d::r => match s.nat d,route s r with
    | some i,some out => some (i::out)
    | _,_ => none
  | _ => none

theorem routed (go : Walk s root acc v q pi x) (one : solo q = true) : route s q = some pi := by
  induction go with
  | here => rfl
  | @step _ _ _ q _ _ r _ _ opens _ _ ih =>
    have parts : solo q = true ∧ solo r = true := by simpa [solo] using one
    have ih := ih parts.2
    unfold Opens at opens
    split at opens <;> simp_all [route]
    simp [solo] at parts

theorem rerouted (same : ∀ d, mentions d q = true → s.nat d = t.nat d) : route s q = route t q := by
  fun_induction route s q <;> simp_all [route,mentions]

/-! Writes. -/

theorem getAppend {a b : List Nat} : get (a ++ b) v = (get a v).bind (get b) := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨k,xs⟩ := v
    simp only [List.cons_append,get]
    cases xs[i]? with
    | none => rfl
    | some c => exact ih

theorem relabel {i : Nat} (write : patch (i::path) x new = some y) :
    y.kind = x.kind ∧ y.children.length = x.children.length := by
  obtain ⟨k,xs⟩ := x
  simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at write
  obtain ⟨_,_,_,_,rfl⟩ := write
  exact ⟨rfl,by simp [Value.children]⟩

/-- `y` replaces `x` at a path that the write did not pass, or passed. -/
def Touched (path pi : List Nat) (x new y : Value) : Prop :=
  y = x ∨ ∃ rho, path = pi ++ rho ∧ patch rho x new = some y

theorem viewed (write : patch path v new = some w) (seen : get pi w = some y)
    (out : ¬ path <+: pi ∨ path = pi) : ∃ x, get pi v = some x ∧ Touched path pi x new y := by
  induction pi generalizing path v w with
  | nil => cases seen; exact ⟨v,rfl,.inr ⟨path,rfl,write⟩⟩
  | cons i pi ih =>
    cases path with
    | nil => simp at out
    | cons j path =>
      obtain ⟨k,xs⟩ := v
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at write
      obtain ⟨c,child,z,deeper,rfl⟩ := write
      have valid := (List.getElem?_eq_some_iff.mp child).choose
      by_cases same : j = i
      · subst same
        simp only [get,Option.bind_eq_bind,List.getElem?_set,valid,if_true] at seen
        obtain ⟨x,at',rest⟩ := ih deeper seen (by simpa [List.cons_prefix_cons] using out)
        refine ⟨x,by simp [get,child,at'],?_⟩
        rcases rest with rfl | ⟨rho,rfl,more⟩
        · exact .inl rfl
        · exact .inr ⟨rho,rfl,more⟩
      · refine ⟨y,?_,.inl rfl⟩
        simpa [get,same] using seen

theorem through (go : Walk s root acc v q pi x) (write : patch path v new = some w)
    (out : ¬ path <+: pi ∨ path = pi) :
    ∃ y, Walk s root acc w q pi y ∧ Touched path pi x new y := by
  induction go generalizing path w with
  | here => exact ⟨w,.here,.inr ⟨path,rfl,write⟩⟩
  | @step acc k xs q i c r pi x opens child rest ih =>
    cases path with
    | nil => simp at out
    | cons j path =>
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at write
      obtain ⟨c',child',z,deeper,rfl⟩ := write
      have valid := (List.getElem?_eq_some_iff.mp child').choose
      have opens' : Opens s root acc k (xs.set j z).length q i := by simpa using opens
      by_cases same : j = i
      · subst same
        rw [child] at child'
        cases child'
        obtain ⟨y,go,touch⟩ := ih deeper (by simpa [List.cons_prefix_cons] using out)
        refine ⟨y,.step opens' (by simp [valid]) go,?_⟩
        rcases touch with rfl | ⟨rho,rfl,more⟩
        · exact .inl rfl
        · exact .inr ⟨rho,rfl,more⟩
      · exact ⟨x,.step opens' (by simpa [same] using child) rest,.inl rfl⟩

theorem restore (write : patch path v new = some w) (seen : get path v = some x) :
    patch path w x = some v := by
  induction path generalizing v w with
  | nil => cases seen; rfl
  | cons i path ih =>
    obtain ⟨k,xs⟩ := v
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at write
    obtain ⟨c,child,z,deeper,rfl⟩ := write
    have valid := (List.getElem?_eq_some_iff.mp child).choose
    have back := ih deeper (by simpa [get,child] using seen)
    have same : xs[i] = c := by simpa [List.getElem?_eq_getElem valid] using child
    simp [patch,valid,back,← same]

theorem getOwners (none : v.owners = []) (seen : get pi v = some x) : x.owners = [] := by
  induction pi generalizing v with
  | nil => cases seen; exact none
  | cons i pi ih =>
    obtain ⟨k,xs⟩ := v
    simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
    obtain ⟨c,child,seen⟩ := seen
    exact ih ((ownersNil.mp none).2 c (List.mem_of_getElem? child)) seen

theorem patchOwners (write : patch path v new = some w) (none : v.owners = []) (clean : new.owners = []) :
    w.owners = [] := by
  induction path generalizing v w with
  | nil => cases write; exact clean
  | cons i path ih =>
    obtain ⟨k,xs⟩ := v
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at write
    obtain ⟨c,child,z,deeper,rfl⟩ := write
    rw [ownersNil] at none ⊢
    refine ⟨none.1,fun y inside => ?_⟩
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact none.2 y old
    · exact ih deeper (none.2 c (List.mem_of_getElem? child))

theorem writes (seen : get path v = some x) : ∃ w, patch path v new = some w := by
  induction path generalizing v with
  | nil => exact ⟨new,rfl⟩
  | cons i path ih =>
    obtain ⟨k,xs⟩ := v
    simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
    obtain ⟨c,child,seen⟩ := seen
    obtain ⟨z,deeper⟩ := ih seen
    exact ⟨_,by simp [patch,child,deeper]; rfl⟩

theorem solid : ∀ v : Value, (∀ pi x, get pi v = some x → x.kind ≠ .hole) → v.live = true
  | .node k xs,all => liveNode.mpr ⟨all [] _ rfl,fun x inside => solid x fun pi y seen => by
      obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp inside
      exact all (i::pi) y (by simpa [get,here] using seen)⟩

theorem liveGet (live : v.live = true) (seen : get pi v = some x) : x.kind ≠ .hole := by
  have := getEvery live seen
  obtain ⟨k,xs⟩ := x
  exact (liveNode.mp this).1

/-! Types along a place. `ok` supplies the checks that a step needs. -/

variable {p : Program} {ty u : Ty} {ok : List Proj → Proj → Option Nat → Bool} {pre : List Proj}

/-- The payload types of a variant of an enum or `Option`. -/
def payload (p : Program) (ty : Ty) (k : Nat) : Option (List Ty) :=
  match strip p 64 ty with
  | .Option t => if k = 0 then some [] else if k = 1 then some [t] else none
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => if k < d.variants.length then some ((d.payloads[k]?).getD []) else none
    | _ => none
  | _ => none

def fields (p : Program) (ty : Ty) : Option (List FieldDef) :=
  match strip p 64 ty with
  | .Struct i => match p.types[i]? with
    | some (.Struct d) => some d.fields
    | _ => none
  | _ => none

/-- The element type of an array or a slice, and the length if the type has it. -/
def row (p : Program) (ty : Ty) : Option (Ty × Option Nat) :=
  match strip p 64 ty with
  | .Array t n => some (t,some n)
  | .Slice t | .Vec t => some (t,none)
  | _ => none

/-- The type of a place without a range. `ok` accepts an index together with
    the length of its array, and a variant. -/
def follow (p : Program) (ok : List Proj → Proj → Option Nat → Bool) : List Proj → Ty → List Proj → Option Ty
  | _,ty,[] => some ty
  | pre,ty,.Field i::r => do
    let f ← (← fields p ty)[i]?
    follow p ok (pre ++ [.Field i]) f.ty r
  | pre,ty,.Deref::r =>
    match strip p 64 ty with
    | .Box t => follow p ok (pre ++ [.Deref]) t r
    | _ => none
  | pre,ty,.Index d::r => do
    let (t,n) ← row p ty
    guard (ok pre (.Index d) n)
    follow p ok (pre ++ [.Index d]) t r
  | pre,ty,.Variant k::.Field i::r => do
    guard (ok pre (.Variant k) none)
    let t ← (← payload p ty k)[i]?
    follow p ok (pre ++ [.Variant k,.Field i]) t r
  | _,_,_ => none

theorem ofFields {fs : List FieldDef} (known : fields p ty = some fs) (typed : Has p true ty v)
    (full : v.kind ≠ .hole) : ∃ id xs, v = .node (.record id) xs ∧ xs.length = fs.length ∧
      (∀ (k : Nat) x f, xs[k]? = some x → fs[k]? = some f → Has p true f.ty x) ∧
      ∀ ys : List Value, ys.length = fs.length →
        (∀ (k : Nat) x f, ys[k]? = some x → fs[k]? = some f → Has p true f.ty x) →
        Has p true ty (.node (.record id) ys) := by
  unfold fields at known
  split at known <;> try contradiction
  rename_i id eq
  split at known <;> try contradiction
  rename_i d found
  cases known
  have view := (stripHas (n := 64)).mpr typed
  rw [eq] at view
  cases view with
  | gap => simp [Value.kind] at full
  | record seen len all =>
    rw [found] at seen
    cases seen
    refine ⟨id,_,rfl,len,all,fun ys len all => (stripHas (n := 64)).mp ?_⟩
    rw [eq]
    exact .record found len all

theorem ofPayload {ts : List Ty} (known : payload p ty k' = some ts) (typed : Has p true ty v)
    (tag : tagOf v = some k') : ∃ xs, v = .node v.kind xs ∧ xs.length = ts.length ∧
      (∀ (k : Nat) x t, xs[k]? = some x → ts[k]? = some t → Has p true t x) ∧
      ((∃ id, v.kind = .variant id k') ∨ (v.kind = .some ∧ k' = 1 ∧ xs.length = 1) ∨
        (v.kind = .none ∧ k' = 0 ∧ xs = [])) ∧
      ∀ ys : List Value, ys.length = ts.length →
        (∀ (k : Nat) x t, ys[k]? = some x → ts[k]? = some t → Has p true t x) →
        Has p true ty (.node v.kind ys) := by
  unfold payload at known
  have view := (stripHas (n := 64)).mpr typed
  split at known <;> try contradiction
  · rename_i t eq
    rw [eq] at view
    cases view with
    | gap => simp [tagOf] at tag
    | none =>
      simp only [tagOf,Option.some.injEq] at tag
      subst tag
      cases known
      refine ⟨[],rfl,rfl,by simp,.inr (.inr ⟨rfl,rfl,rfl⟩),fun ys len _ => (stripHas (n := 64)).mp ?_⟩
      rw [eq,List.length_eq_zero_iff.mp len]
      exact .none
    | some inner =>
      simp only [tagOf,Option.some.injEq] at tag
      subst tag
      cases known
      refine ⟨[_],rfl,rfl,?_,.inr (.inl ⟨rfl,rfl,rfl⟩),fun ys len all => (stripHas (n := 64)).mp ?_⟩
      · intro k x t a b
        cases k <;> simp at a b
        subst a b
        exact inner
      · rw [eq]
        match ys,len with
        | [y],_ => exact .some (all 0 y t rfl rfl)
  · rename_i id eq
    split at known <;> try contradiction
    rename_i d found
    split at known <;> try contradiction
    rename_i low
    cases known
    rw [eq] at view
    cases view with
    | gap => simp [tagOf] at tag
    | variant seen low' len all =>
      rw [found] at seen
      cases seen
      simp only [tagOf,Option.some.injEq] at tag
      subst tag
      refine ⟨_,rfl,len,all,.inl ⟨id,rfl⟩,fun ys len all => (stripHas (n := 64)).mp ?_⟩
      rw [eq]
      exact .variant found low len all

/-- An array, slice or vector of a known element type. Other elements of this
    type may take their places. Only a vector owns something itself. -/
theorem ofRow {h : Bool} {t : Ty} {m : Option Nat} (known : row p ty = some (t,m)) (typed : Has p h ty v)
    (full : v.kind ≠ .hole) : ∃ k xs, v = .node k xs ∧ k.row = true ∧ (free p false 64 ty = true → k.owns = []) ∧
      (∀ n, m = some n → xs.length = n) ∧ (m = none → xs.length < 2^64) ∧ (∀ x ∈ xs, Has p h t x) ∧
      ∀ (h' : Bool) (ys : List Value), ys.length = xs.length → (∀ x ∈ ys, Has p h' t x) → Has p h' ty (.node k ys) := by
  have view := (stripHas (n := 64)).mpr typed
  unfold row at known
  split at known <;> cases known <;> rename_i eq <;> rw [eq] at view <;> cases view
  · simp [Value.kind] at full
  · rename_i xs all
    refine ⟨_,_,rfl,rfl,fun _ => rfl,by simp,by simp,all,fun h' ys len all => (stripHas (n := 64)).mp ?_⟩
    rw [eq,← len]
    exact .array all
  · simp [Value.kind] at full
  · rename_i xs len all
    refine ⟨_,_,rfl,rfl,fun _ => rfl,by simp,fun _ => len,all,fun h' ys len' all => (stripHas (n := 64)).mp ?_⟩
    rw [eq]
    exact .slice (by omega) all
  · simp [Value.kind] at full
  · rename_i xs len all
    refine ⟨_,_,rfl,rfl,fun none => absurd eq (freeVec none),by simp,
      fun _ => Nat.lt_of_le_of_lt len.1 len.2,all,fun h' ys len' all => (stripHas (n := 64)).mp ?_⟩
    rw [eq]
    exact .vec (by omega) all

theorem ofBox {t : Ty} (known : strip p 64 ty = .Box t) (typed : Has p true ty v)
    (full : v.kind ≠ .hole) : ∃ id x, v = .node (.box id) [x] ∧ Has p true t x ∧
      ∀ y, Has p true t y → Has p true ty (.node (.box id) [y]) := by
  have view := (stripHas (n := 64)).mpr typed
  rw [known] at view
  cases view with
  | gap => simp [Value.kind] at full
  | box inner =>
    refine ⟨_,_,rfl,inner,fun y all => (stripHas (n := 64)).mp ?_⟩
    rw [known]
    exact .box all

/-- One step keeps the type of the child, and a child of this type can be
    put back. -/
theorem stepped {xs : List Value} {c : Value} (opens : Opens s root acc k xs.length q i)
    (child : xs[i]? = some c) (typed : Has p true ty (.node k xs))
    (types : follow p ok pre ty (q ++ r) = some u) :
    ∃ t, follow p ok (pre ++ q) t r = some u ∧ Has p true t c ∧
      ∀ z, Has p true t z → Has p true ty (.node k (xs.set i z)) := by
  have valid := (List.getElem?_eq_some_iff.mp child).choose
  have swap : ∀ {α : Type} {R : α → Value → Prop} {ts : List α} {t : α} {z : Value}, ts[i]? = some t → R t z →
      (∀ (k : Nat) x t, xs[k]? = some x → ts[k]? = some t → R t x) →
      ∀ (k : Nat) x t, (xs.set i z)[k]? = some x → ts[k]? = some t → R t x := by
    intro α R ts t z at' good all k x t' a b
    by_cases same : i = k
    · subst same
      rw [at'] at b
      cases b
      simp [valid] at a
      exact a ▸ good
    · exact all k x t' (by simpa [same] using a) b
  unfold Opens at opens
  split at opens
  · subst opens
    simp only [List.cons_append,List.nil_append,follow,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨fs,known,f,at',types⟩ := types
    obtain ⟨id,ys,eq,len,all,back⟩ := ofFields known typed (by simp [Value.kind])
    cases eq
    exact ⟨_,types,all _ _ _ child at',fun z good => back _ (by simpa using len)
      (swap (R := fun f x => Has p true f.ty x) at' good all)⟩
  · rename_i one
    subst opens
    simp only [List.cons_append,List.nil_append,follow] at types
    split at types <;> try contradiction
    rename_i known
    obtain ⟨id,x,eq,good,back⟩ := ofBox known typed (by simp [Value.kind])
    cases eq
    cases child
    exact ⟨_,types,good,back⟩
  · obtain ⟨rfl,rfl⟩ := opens
    simp only [List.cons_append,List.nil_append,follow,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨_,_,ts,known,t,at',types⟩ := types
    obtain ⟨ys,eq,len,all,_,back⟩ := ofPayload known typed rfl
    cases eq
    exact ⟨_,types,all _ _ _ child at',fun z good => back _ (by simpa using len) (swap at' good all)⟩
  · rename_i one
    obtain ⟨rfl,rfl,rfl⟩ := opens
    simp only [List.cons_append,List.nil_append,follow,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨_,_,ts,known,t,at',types⟩ := types
    have tag : tagOf (.node .some xs) = some 1 := by
      match xs,one with
      | [_],_ => rfl
    obtain ⟨ys,eq,len,all,_,back⟩ := ofPayload known typed tag
    cases eq
    exact ⟨_,types,all _ _ _ child at',fun z good => back _ (by simpa using len) (swap at' good all)⟩
  · simp only [List.cons_append,List.nil_append,follow,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨⟨t,m⟩,known,_,_,types⟩ := types
    obtain ⟨_,ys,eq,_,_,_,_,all,back⟩ := ofRow known typed (fun gap => by
      simp only [Value.kind] at gap; subst gap; simp [Kind.row] at opens)
    cases eq
    refine ⟨_,types,all c (List.mem_of_getElem? child),fun z good => back _ _ (by simp) ?_⟩
    intro x inside
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact all x old
    · exact good
  · simp only [List.cons_append,List.nil_append,follow,reduceCtorEq] at types
  · contradiction

/-- A resolved place holds a value of its type, and a value of this type can
    be written there. -/
theorem lands (go : Walk s root acc v q pi x) (typed : Has p true ty v)
    (types : follow p ok pre ty q = some u) :
    Has p true u x ∧ ∀ new w, Has p true u new → patch pi v new = some w → Has p true ty w := by
  induction go generalizing pre ty with
  | here =>
    simp only [follow,Option.some.injEq] at types
    subst types
    exact ⟨typed,fun new w good write => by cases write; exact good⟩
  | step opens child rest ih =>
    obtain ⟨t,types,good,back⟩ := stepped opens child typed types
    obtain ⟨last,write⟩ := ih good types
    refine ⟨last,fun new w fine wrote => ?_⟩
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at wrote
    obtain ⟨c',child',z,deeper,rfl⟩ := wrote
    rw [child] at child'
    cases child'
    exact back z (write new z fine deeper)

/-- What a static place check must know about the store. -/
structure Known (s : Store) (root : Nat) (ok : List Proj → Proj → Option Nat → Bool) (pre : List Proj)
    (acc : List Nat) (v : Value) (q : List Proj) : Prop where
  full : ∀ a b pi y, q = a ++ b → b ≠ [] → Walk s root acc v a pi y → y.kind ≠ .hole
  index : ∀ a b d n pi y, q = a ++ .Index d :: b → ok (pre ++ a) (.Index d) n = true →
    Walk s root acc v a pi y → y.kind.row = true → (∀ m, n = some m → y.children.length = m) →
    ∃ i, s.nat d = some i ∧ Data.Ticket.mk root (acc ++ pi) d y.children.length i ∈ s.tickets ∧ i < y.children.length
  tag : ∀ a b k pi y, q = a ++ .Variant k :: b → ok (pre ++ a) (.Variant k) none = true →
    Walk s root acc v a pi y → tagOf y = some k

theorem Known.next {xs : List Value} {c : Value} (known : Known s root ok pre acc (.node k xs) (q ++ r))
    (opens : Opens s root acc k xs.length q i) (child : xs[i]? = some c) :
    Known s root ok (pre ++ q) (acc ++ [i]) c r where
  full a b pi y eq more go :=
    known.full (q ++ a) b (i::pi) y (by simp [eq]) more (.step opens child go)
  index a b d n pi y eq good go row len := by
    simpa using known.index (q ++ a) b d n (i::pi) y (by simp [eq]) (by simpa using good) (.step opens child go) row len
  tag a b k pi y eq good go :=
    known.tag (q ++ a) b k (i::pi) y (by simp [eq]) (by simpa using good) (.step opens child go)

/-- A checked place resolves in the store. -/
theorem finds (types : follow p ok pre ty q = some u) (typed : Has p true ty v)
    (known : Known s root ok pre acc v q) : ∃ pi x, Walk s root acc v q pi x := by
  fun_induction follow p ok pre ty q generalizing acc v
  case case1 => exact ⟨[],v,.here⟩
  case case2 pre ty i r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at types
    obtain ⟨fs,shape,f,at',types⟩ := types
    obtain ⟨id,xs,rfl,len,all,_⟩ := ofFields shape typed
      (known.full [] _ [] v rfl (by simp) .here)
    have lt : i < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at').choose
    have child := List.getElem?_eq_getElem lt
    have opens : Opens s root acc (.record id) xs.length [.Field i] i := rfl
    obtain ⟨pi,x,go⟩ := ih f types (all _ _ _ child at') (known.next (q := [_]) opens child)
    exact ⟨_,x,.step opens child go⟩
  case case3 pre ty r t shape ih =>
    obtain ⟨id,x,rfl,good,_⟩ := ofBox shape typed (known.full [] _ [] v rfl (by simp) .here)
    have opens : Opens s root acc (.box id) [x].length [.Deref] 0 := rfl
    obtain ⟨pi,x,go⟩ := ih types good (known.next (q := [_]) opens rfl)
    exact ⟨_,x,.step opens rfl go⟩
  case case4 => contradiction
  case case5 pre ty d r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at types
    obtain ⟨⟨t,n⟩,shape,_,good,types⟩ := types
    obtain ⟨k,xs,rfl,isRow,_,len,_,all,_⟩ := ofRow shape typed (known.full [] _ [] v rfl (by simp) .here)
    obtain ⟨i,val,ticket,lt⟩ := known.index [] r d n [] _ rfl (by simpa using good) .here isRow len
    have child := List.getElem?_eq_getElem lt
    have opens : Opens s root acc k xs.length [.Index d] i := opensRow.mpr ⟨isRow,val,by simpa using ticket⟩
    obtain ⟨pi,x,go⟩ := ih t types (all _ (List.getElem_mem lt)) (known.next (q := [_]) opens child)
    exact ⟨_,x,.step opens child go⟩
  case case6 pre ty k i r ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at types
    obtain ⟨_,good,ts,shape,t,at',types⟩ := types
    have tag := known.tag [] _ k [] v rfl (by simpa using good) .here
    obtain ⟨xs,eq,len,all,label,_⟩ := ofPayload shape typed tag
    have lt : i < xs.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp at').choose
    have child := List.getElem?_eq_getElem lt
    have opens : Opens s root acc v.kind xs.length [.Variant k,.Field i] i := by
      rcases label with ⟨id,eq⟩ | ⟨eq,rfl,one⟩ | ⟨_,_,rfl⟩
      · rw [eq]; exact ⟨rfl,rfl⟩
      · rw [eq,one]; exact ⟨rfl,by omega,by omega⟩
      · simp at lt
    rw [eq] at known
    obtain ⟨pi,x,go⟩ := ih t types (all _ _ _ child at') (known.next (q := [_,_]) opens child)
    rw [eq]
    exact ⟨_,x,.step opens child go⟩
  case case7 => contradiction

#print axioms walks
#print axioms resolves
#print axioms divided
#print axioms overlap
#print axioms carried
#print axioms viewed
#print axioms through
#print axioms restore
#print axioms lands
#print axioms finds
end Makoto.S1.Raw.Full.Static
