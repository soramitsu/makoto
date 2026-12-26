import DataFullNumber

/-! Values with `Option` and enum variants, places through payloads, and
    the slot store. A hole is a coordinate without a value. A box or the
    storage of a vector carries a logical identity which no operation can
    create. A vector without storage has none. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

inductive Kind where
  | hole | unit | bit (b : Bool) | number (v : Int) (ty : IntTy)
  | record (id : Nat) | array | box (id : Nat)
  | none | some | variant (ty index : Nat)
  | vec (id : Option Nat) (cap : Nat)
  deriving DecidableEq

inductive Value where
  | node (kind : Kind) (children : List Value)

abbrev empty := Value.node .hole []
abbrev unit := Value.node .unit []
def number (i : Int) (t : IntTy) := Value.node (.number i t) []
def bit (b : Bool) := Value.node (.bit b) []
def boxed (id : Nat) (v : Value) := Value.node (.box id) [v]

def Value.kind : Value → Kind | .node k _ => k
def Value.children : Value → List Value | .node _ xs => xs

def Kind.owns : Kind → List Nat
  | .box i => [i]
  | .vec i _ => i.toList
  | _ => []

def Value.owners : Value → List Nat
  | .node k xs => k.owns ++ xs.flatMap Value.owners
termination_by v => sizeOf v

/-- A property of every node, given its label and number of children. The
    measure is a number, so the kernel can evaluate it. -/
def Value.every (P : Kind → Nat → Bool) : Value → Bool
  | .node k xs => P k xs.length && (xs.map (Value.every P)).all id
termination_by v => sizeOf v

def filled : Kind → Nat → Bool := fun k _ => decide (k ≠ .hole)
abbrev Value.live (v : Value) := v.every filled

/-- Labels of values whose children are numbered elements. -/
def Kind.row : Kind → Bool
  | .array | .vec _ _ => true
  | _ => false

/-- Representability: integers lie in their type, lengths in `usize` and
    variant indices in `u32`. A vector is not longer than its capacity. -/
def small : Kind → Nat → Bool
  | .number n t,_ => Data.inRange t n
  | .array,n => decide (n < 2^64)
  | .vec _ c,n => decide (n ≤ c ∧ c < 2^64)
  | .variant _ k,_ => decide (k < 2^32)
  | _,_ => true

abbrev Value.sound (v : Value) := v.every small

mutual
def same : Value → Value → Bool
  | .node a xs,.node b ys => decide (a = b) && sameAll xs ys
def sameAll : List Value → List Value → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && sameAll xs ys
  | _,_ => false
end

mutual
theorem sameTrue : ∀ x y : Value, same x y = true ↔ x = y
  | .node a xs,.node b ys => by simp [same,sameAllTrue xs ys]
theorem sameAllTrue : ∀ xs ys : List Value, sameAll xs ys = true ↔ xs = ys
  | [],[] => by simp [sameAll]
  | [],_::_ => by simp [sameAll]
  | _::_,[] => by simp [sameAll]
  | x::xs,y::ys => by simp [sameAll,sameTrue x y,sameAllTrue xs ys]
end

instance : DecidableEq Value := fun x y => decidable_of_iff _ (sameTrue x y)

/-- The variant index of an enum or `Option`. -/
def tagOf : Value → Option Nat
  | .node (.variant _ k) _ => some k
  | .node .none [] => some 0
  | .node .some [_] => some 1
  | _ => none

def get : List Nat → Value → Option Value
  | [],v => some v
  | i::is,.node _ xs => do get is (← xs[i]?)

def patch : List Nat → Value → Value → Option Value
  | [],_,new => some new
  | i::is,.node k xs,new => do
    let next ← patch is (← xs[i]?) new
    return .node k (xs.set i next)

/-- Refinements are erased. Linear structs and payload enums are ordinary
    records of their fields here. Linearity is a rule of the validator. -/
def fits (p : Program) (holes : Bool) : Nat → Ty → Value → Bool
  | 0,_,_ => false
  | _+1,_,.node .hole [] => holes
  | _+1,.Unit,.node .unit [] => true
  | _+1,.Bool,.node (.bit _) [] => true
  | _+1,.Int t,.node (.number n u) [] => decide (t = u) && Data.inRange t n
  | n+1,.Box t,.node (.box _) [v] => fits p holes n t v
  | n+1,.Array t len,.node .array xs => xs.length == len && xs.all (fits p holes n t)
  | n+1,.Slice t,.node .array xs => decide (xs.length < 2^64) && xs.all (fits p holes n t)
  | n+1,.Vec t,.node (.vec _ c) xs => decide (xs.length ≤ c ∧ c < 2^64) && xs.all (fits p holes n t)
  | _+1,.Option _,.node .none [] => true
  | n+1,.Option t,.node .some [v] => fits p holes n t v
  | n+1,.Struct i,.node (.record j) xs =>
    match p.types[i]? with
    | some (.Struct d) => i == j && xs.length == d.fields.length &&
        (xs.zip d.fields).all fun (x,f) => fits p holes n f.ty x
    | _ => false
  | n+1,.Enum i,.node (.variant j k) xs =>
    match p.types[i]? with
    | some (.Enum d) => i == j && decide (k < d.variants.length) &&
        (let tys := (d.payloads[k]?).getD []
         xs.length == tys.length && (xs.zip tys).all fun (x,t) => fits p holes n t x)
    | _ => false
  | n+1,.Refined i,v =>
    match p.types[i]? with
    | some (.Refine d) => fits p holes n d.base v
    | _ => false
  | _,_,_ => false

abbrev Ticket := Data.Ticket

structure Store where
  locals : List Value
  retired : List Nat := []
  tickets : List Ticket := []

def Store.ids (s : Store) := s.locals.flatMap Value.owners
def Store.inventory (s : Store) := s.retired ++ s.ids
def Store.every (P : Kind → Nat → Bool) (s : Store) := s.locals.all (Value.every P)

def typed (p : Program) (f : Func) (s : Store) :=
  s.locals.length == f.locals.length &&
    (s.locals.zip f.locals).all fun (x,d) => fits p true 64 d.ty x

/-- Proof-only integer sequences have a coordinate but no executable
    representation. Their only possible typed runtime content is a hole. -/
def ghostSlot (d : LocalDecl) : Bool :=
  match d.ty with
  | .Seq (.Int _) => d.ghost && !d.isMutable
  | _ => false

def slotKinds (count : Nat) (locals : List LocalDecl) : Bool :=
  locals.zipIdx.all fun (d,i) => !d.ghost || (decide (count ≤ i) && ghostSlot d)

theorem slotKindsPlain {locals : List LocalDecl} {count : Nat}
    (plain : (locals.all fun d => !d.ghost) = true) : slotKinds count locals = true := by
  refine List.all_eq_true.mpr fun ⟨d,i⟩ inside => Bool.or_eq_true_iff.mpr (.inl ?_)
  exact List.all_eq_true.mp plain d (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inside))

def init (p : Program) (f : Func) (args : List Value) : Option Store := do
  guard (args.length = f.params.length ∧ args.length ≤ f.locals.length)
  guard (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode = .Value))
  guard (slotKinds f.params.length f.locals)
  guard (args.all Value.live)
  let s : Store := ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩
  guard (typed p f s && decide s.inventory.Nodup)
  return s

def Store.replace (s : Store) (i : Nat) (x : Value) : Option Store := do
  guard (i < s.locals.length)
  return {s with locals := s.locals.set i x, tickets := s.tickets.filter (·.dst != i)}

def Store.nat (s : Store) (i : Nat) : Option Nat := do
  let .node (.number n .Usize) [] ← s.locals[i]? | none
  guard (0 ≤ n)
  return n.toNat

/-- A payload projection names the variant and then the field. It succeeds
    only on a value that holds this variant. -/
def resolve (s : Store) (root : Nat) : List Proj → List Nat → Value → Option (List Nat)
  | [],path,_ => some path
  | .Field i::rest,path,.node (.record _) xs => do
    resolve s root rest (path ++ [i]) (← xs[i]?)
  | .Deref::rest,path,.node (.box _) [v] => resolve s root rest (path ++ [0]) v
  | .Index d::rest,path,.node k xs => do
    guard (k.row = true)
    let i ← s.nat d
    guard (Data.Ticket.mk root path d xs.length i ∈ s.tickets)
    resolve s root rest (path ++ [i]) (← xs[i]?)
  | .Variant k::.Field i::rest,path,.node (.variant _ j) xs => do
    guard (j = k)
    resolve s root rest (path ++ [i]) (← xs[i]?)
  | .Variant k::.Field i::rest,path,.node .some [v] => do
    guard (k = 1 ∧ i = 0)
    resolve s root rest (path ++ [0]) v
  | _,_,_ => none

def locate (s : Store) (p : Place) : Option (Value × List Nat × Value) := do
  let owner ← s.locals[p.localId]?
  let path ← resolve s p.localId p.proj [] owner
  return (owner,path,← get path owner)

def load (s : Store) (p : Place) : Option Value := do
  let (_,_,x) ← locate s p
  guard x.live
  return x

/-- A place that ends in a range: the place of the array and the two ends. -/
def cut : List Proj → Option (List Proj × Nat × Nat)
  | [] => none
  | [.Range lo hi] => some ([],lo,hi)
  | z::r => (cut r).map fun e => (z::e.1,e.2)

/-- A place that resolves to one node has no range. -/
theorem wholly {s : Store} {root : Nat} {q : List Proj} {path out : List Nat} {v : Value}
    (ok : resolve s root q path v = some out) : cut q = none := by
  fun_induction resolve s root q path v generalizing out
  case case1 => rfl
  case case7 => contradiction
  case case3 ih => simpa only [cut,Option.map_eq_none_iff] using ih ok
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    simp only [cut,Option.map_eq_none_iff]
  case case2 ih => obtain ⟨_,_,ok⟩ := ok; exact ih _ ok
  case case4 ih => obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := ok; exact ih _ _ ok
  case case5 ih => obtain ⟨_,_,_,_,ok⟩ := ok; exact ih _ ok
  case case6 ih => obtain ⟨_,_,ok⟩ := ok; exact ih ok

/-- Neighbouring elements of an array, with the path and label of the array. -/
structure Row where
  root : Value
  path : List Nat
  kind : Kind
  elems : List Value
  lo : Nat
  hi : Nat

def Row.value (w : Row) : Value := .node .array ((w.elems.take w.hi).drop w.lo)

/-- The root after these elements were replaced. -/
def Row.fill (w : Row) (ys : List Value) : Option Value :=
  patch w.path w.root (.node w.kind (w.elems.take w.lo ++ ys ++ w.elems.drop w.hi))

/-- The elements that a place names: all elements of an array, or those of a
    range. Both ends of a range need the record of a check against this array
    including its path, its length and their values. -/
def rowAt (s : Store) (q : Place) : Option Row :=
  match cut q.proj with
  | none => do
    let (root,path,v) ← locate s q
    guard (v.kind.row = true)
    return ⟨root,path,v.kind,v.children,0,v.children.length⟩
  | some (base,lo,hi) => do
    let (root,path,v) ← locate s ⟨q.localId,base⟩
    guard (v.kind.row = true)
    let a ← s.nat lo
    let b ← s.nat hi
    guard (Data.Ticket.mk q.localId path lo v.children.length a ∈ s.tickets ∧
      Data.Ticket.mk q.localId path hi v.children.length b ∈ s.tickets ∧ a ≤ b ∧ b ≤ v.children.length)
    return ⟨root,path,v.kind,v.children,a,b⟩

/-- Whether an access is to elements: of a range, or of a whole array that a
    slice stands for. -/
def partly (q : Place) (slice : Bool) : Bool := slice || (cut q.proj).isSome

/-- The complete value that a place shows. -/
def view (s : Store) (q : Place) (slice : Bool) : Option Value := do
  if partly q slice then
    let w ← rowAt s q
    guard w.value.live
    return w.value
  else load s q

/-- The value of a place moves out and leaves a hole. If only elements move,
    then each leaves its own hole and the array keeps its length. -/
def take (s : Store) (q : Place) (slice : Bool) : Option (Value × Store) := do
  if partly q slice then
    let w ← rowAt s q
    guard w.value.live
    return (w.value,← s.replace q.localId (← w.fill (List.replicate (w.hi-w.lo) empty)))
  else
    let (root,path,v) ← locate s q
    guard v.live
    return (v,← s.replace q.localId (← patch path root empty))

/-- Dropping a complete value retires its identities. It is also defined on
    an affine value that owns nothing, such as an empty `Option`. -/
def dropAt (s : Store) (p : Place) : Option Store :=
  match p with
  | ⟨_,[]⟩ => do
    let (root,path,v) ← locate s p
    guard v.live
    let next ← patch path root empty
    let t ← s.replace p.localId next
    return {t with retired := v.owners ++ s.retired}
  | _ => do
    let (v,t) ← take s p false
    return {t with retired := v.owners ++ t.retired}

/-- Both cases take the value and retire what it owns. -/
theorem dropTakes (s : Store) (p : Place) : dropAt s p = (do
    let (v,t) ← take s p false
    return {t with retired := v.owners ++ t.retired}) := by
  obtain ⟨l,q⟩ := p
  cases q with
  | cons => rfl
  | nil =>
    simp only [dropAt,take,partly,cut,Option.isSome_none,Bool.or_self,Bool.false_eq_true,if_false,
      Option.bind_eq_bind,Option.pure_def,Option.bind_assoc,Option.bind_some,Store.replace]

def assign (s : Store) (p : Place) (v : Value) : Option Store := do
  let (root,path,old) ← locate s p
  guard (v.live && old.owners.isEmpty)
  s.replace p.localId (← patch path root v)

/-- A lent value comes back. If the place still holds an array, then only its
    elements were lent. Exactly these return, and the length stays. -/
def give (s : Store) (q : Place) (v : Value) : Option Store :=
  match rowAt s q with
  | none => assign s q v
  | some w => do
    let .node .array ys := v | none
    guard (ys.length = w.hi - w.lo ∧ v.live ∧ w.value.owners.isEmpty)
    s.replace q.localId (← w.fill ys)

theorem written {path : List Nat} {v x w : Value} (ok : patch path v x = some w) :
    get path w = some x := by
  induction path generalizing v w with
  | nil => cases ok; rfl
  | cons i is ih =>
    cases v with
    | node k xs =>
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨child,found,next,changed,rfl⟩ := ok
      have valid := (List.getElem?_eq_some_iff.mp found).choose
      simp [get,valid,ih changed]

theorem intact {i j : Nat} {is rest : List Nat} {v x w : Value}
    (ok : patch (i::is) v x = some w) (other : j ≠ i) :
    get (j::rest) w = get (j::rest) v := by
  cases v with
  | node k xs =>
    simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    simp [get,Ne.symm other]

variable {P : Kind → Nat → Bool}

theorem getEvery {path : List Nat} {v x : Value} (all : v.every P = true)
    (seen : get path v = some x) : x.every P = true := by
  induction path generalizing v with
  | nil => cases seen; exact all
  | cons i is ih =>
    cases v with
    | node k xs =>
      simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
      obtain ⟨child,found,deeper⟩ := seen
      simp only [Value.every,Bool.and_eq_true,List.all_map,List.all_eq_true] at all
      exact ih (all.2 child (List.mem_of_getElem? found)) deeper

theorem patchEvery {path : List Nat} {v x w : Value} (all : v.every P = true)
    (new : x.every P = true) (ok : patch path v x = some w) : w.every P = true := by
  induction path generalizing v w with
  | nil => cases ok; exact new
  | cons i is ih =>
    cases v with
    | node k xs =>
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨child,found,next,changed,rfl⟩ := ok
      simp only [Value.every,Bool.and_eq_true,List.all_map,List.all_eq_true,List.length_set] at all ⊢
      refine ⟨all.1,fun y inside => ?_⟩
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact all.2 y old
      · exact ih (all.2 child (List.mem_of_getElem? found)) changed

/-- A checked index is within the array it was checked against. -/
theorem indexed {s : Store} {root d : Nat} {rest : List Proj} {path out : List Nat} {k : Kind}
    {xs : List Value} (ok : resolve s root (.Index d::rest) path (.node k xs) = some out) :
    ∃ i, s.nat d = some i ∧ Data.Ticket.mk root path d xs.length i ∈ s.tickets ∧ i < xs.length := by
  simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,i,seen,_,ticket,x,found,_⟩ := ok
  exact ⟨i,seen,by simpa [guard] using ticket,(List.getElem?_eq_some_iff.mp found).choose⟩

/-- A payload is addressed only while its variant is present. -/
theorem payload {s : Store} {root k i : Nat} {rest : List Proj} {path out : List Nat}
    {v : Value} (ok : resolve s root (.Variant k::.Field i::rest) path v = some out) :
    tagOf v = some k ∧ i < v.children.length := by
  obtain ⟨tag,xs⟩ := v
  cases tag <;> try contradiction
  case some =>
    rcases xs with _ | ⟨x,_ | _⟩ <;> try contradiction
    simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,both,_⟩ := ok
    have : k = 1 ∧ i = 0 := by simpa [guard] using both
    simp [tagOf,Value.children,this]
  case variant ty j =>
    simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,eq,x,found,_⟩ := ok
    have : j = k := by simpa [guard] using eq
    exact ⟨congrArg _ this,(List.getElem?_eq_some_iff.mp found).choose⟩

theorem atPlace {s : Store} {q : Place} {root v : Value} {path : List Nat}
    (ok : locate s q = some (root,path,v)) :
    s.locals[q.localId]? = some root ∧ get path root = some v := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,h,_,_,_,seen,rfl,rfl,rfl⟩ := ok
  exact ⟨h,seen⟩

theorem loadAt {s : Store} {q : Place} {v : Value} (ok : load s q = some v) :
    ∃ root path, locate s q = some (root,path,v) ∧ v.live = true := by
  simp only [load,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨⟨root,path,x⟩,found,_,live,rfl⟩ := ok
  exact ⟨root,path,found,by simpa [guard] using live⟩

theorem loadEvery {s : Store} {q : Place} {v : Value} (all : s.every P = true)
    (ok : load s q = some v) : v.every P = true := by
  obtain ⟨root,path,found,_⟩ := loadAt ok
  obtain ⟨slot,seen⟩ := atPlace found
  exact getEvery (List.all_eq_true.mp all root (List.mem_of_getElem? slot)) seen

theorem replaceEvery {s t : Store} {i : Nat} {x : Value} (all : s.every P = true)
    (new : x.every P = true) (ok : s.replace i x = some t) : t.every P = true := by
  simp only [Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  simp only [Store.every,List.all_eq_true] at all ⊢
  intro y inside
  rcases List.mem_or_eq_of_mem_set inside with old | rfl
  · exact all y old
  · exact new

theorem assignEvery {s t : Store} {q : Place} {v : Value} (all : s.every P = true)
    (new : v.every P = true) (ok : assign s q v = some t) : t.every P = true := by
  simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨root,path,old⟩,found,_,_,next,changed,stored⟩ := ok
  have slot := List.all_eq_true.mp all root (List.mem_of_getElem? (atPlace found).1)
  exact replaceEvery all (patchEvery slot new changed) stored

theorem uncut {s : Store} {q : Place} {e : Value × List Nat × Value} (ok : locate s q = some e) : cut q.proj = none := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,found,_⟩ := ok
  exact wholly found

/-- All elements of the array at a place. -/
theorem fullRow {s : Store} {q : Place} {root : Value} {path : List Nat} {k : Kind} {xs : List Value}
    (ok : locate s q = some (root,path,.node k xs)) (row : k.row = true) :
    rowAt s q = some ⟨root,path,k,xs,0,xs.length⟩ := by
  have whole := uncut ok
  unfold rowAt
  split
  · simp [ok,Value.kind,Value.children,row,guard]
  · rename_i eq; rw [whole] at eq; contradiction

theorem allowed {c : Prop} [Decidable c] {z : Unit} : (guard c : Option Unit) = some z ↔ c := by
  by_cases h : c <;> simp [guard,h]

/-- The named elements lie in an array that the store holds. -/
theorem rowed {s : Store} {q : Place} {w : Row} (ok : rowAt s q = some w) :
    s.locals[q.localId]? = some w.root ∧ get w.path w.root = some (.node w.kind w.elems) ∧
      w.kind.row = true ∧ w.lo ≤ w.hi ∧ w.hi ≤ w.elems.length := by
  unfold rowAt at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,allowed] at ok
  · obtain ⟨⟨root,path,⟨k,xs⟩⟩,found,_,row,rfl⟩ := ok
    exact ⟨(atPlace found).1,(atPlace found).2,row,Nat.zero_le _,Nat.le_refl _⟩
  · obtain ⟨⟨root,path,⟨k,xs⟩⟩,found,_,row,a,_,b,_,_,fine,rfl⟩ := ok
    exact ⟨(atPlace found).1,(atPlace found).2,row,fine.2.2.1,fine.2.2.2⟩

theorem rowEvery {s : Store} {q : Place} {w : Row} (all : s.every P = true) (ok : rowAt s q = some w) :
    P w.kind w.elems.length = true ∧ ∀ x ∈ w.elems, x.every P = true := by
  obtain ⟨slot,seen,_⟩ := rowed ok
  have := getEvery (List.all_eq_true.mp all _ (List.mem_of_getElem? slot)) seen
  simpa [Value.every] using this

theorem fillLength {w : Row} {ys : List Value} (len : ys.length = w.hi - w.lo) (le : w.lo ≤ w.hi)
    (inside : w.hi ≤ w.elems.length) :
    (w.elems.take w.lo ++ ys ++ w.elems.drop w.hi).length = w.elems.length := by
  simp only [List.length_append,List.length_take,List.length_drop,len]; omega

theorem fillEvery {s t : Store} {q : Place} {w : Row} {ys : List Value} {next : Value} (all : s.every P = true)
    (ok : rowAt s q = some w) (len : ys.length = w.hi - w.lo) (new : ∀ y ∈ ys, y.every P = true)
    (changed : w.fill ys = some next) (stored : s.replace q.localId next = some t) : t.every P = true := by
  obtain ⟨slot,_,_,le,inside⟩ := rowed ok
  obtain ⟨label,elems⟩ := rowEvery all ok
  refine replaceEvery all (patchEvery (List.all_eq_true.mp all _ (List.mem_of_getElem? slot)) ?_ changed) stored
  simp only [Value.every,fillLength len le inside,Bool.and_eq_true,List.all_map,List.all_eq_true,List.mem_append]
  refine ⟨label,?_⟩
  rintro x ((old | here) | old)
  · exact elems x (List.mem_of_mem_take old)
  · exact new x here
  · exact elems x (List.mem_of_mem_drop old)

theorem takeEvery {s t : Store} {q : Place} {slice : Bool} {v : Value} (all : s.every P = true)
    (gap : P .hole 0 = true) (ok : take s q slice = some (v,t)) : t.every P = true := by
  have blank : empty.every P = true := by simp [Value.every,gap]
  unfold take at ok
  split at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨w,found,_,_,u,changed,_,stored,_,rfl⟩ := ok
    exact fillEvery all found (by simp) (fun y inside => by rw [List.eq_of_mem_replicate inside]; exact blank) changed stored
  · obtain ⟨⟨root,path,old⟩,found,_,_,u,changed,_,stored,_,rfl⟩ := ok
    have slot := List.all_eq_true.mp all root (List.mem_of_getElem? (atPlace found).1)
    exact replaceEvery all (patchEvery slot blank changed) stored

theorem dropEvery {s t : Store} {q : Place} (all : s.every P = true)
    (gap : P .hole 0 = true) (ok : dropAt s q = some t) : t.every P = true := by
  simp only [dropTakes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨v,u⟩,taken,rfl⟩ := ok
  exact (takeEvery all gap taken : u.every P = true)

#print axioms sameTrue
#print axioms written
#print axioms intact
#print axioms indexed
#print axioms payload
#print axioms assignEvery
#print axioms dropEvery
end Makoto.S1.Raw.Full
