import Loans

/-!
Resolve mutable terminal ranges and element projections on array or
vector roots. A patch records the observed endpoints and callee result.
Every record is checked against the actual index slots and output frame.
-/

namespace Makoto.S1.Loans.Regions

inductive Part where
  | element (slot atIndex : Nat) (value : Value)
  | window (left right lo hi : Nat) (values : List Value)

def Part.projection : Part → Proj
  | .element i .. => .index i
  | .window l h .. => .range l h

def Part.lo : Part → Nat
  | .element _ n _ | .window _ _ n _ _ => n

def Part.hi : Part → Nat
  | .element _ n _ => n + 1
  | .window _ _ _ h _ => h

def Part.result : Part → Value
  | .element _ _ x => x
  | .window _ _ _ _ xs => .array xs

def Part.contents : Part → List Value
  | .element _ _ x => [x]
  | .window _ _ _ _ xs => xs

def Part.put (xs : List Value) : Part → List Value
  | .element _ k x => xs.set k x
  | .window _ _ l h ys => xs.take l ++ ys ++ xs.drop h

def Part.Indices (s : Frame) : Part → Prop
  | .element i k _ => index s i = some k
  | .window a b l h _ => index s a = some l ∧ index s b = some h

def Part.Sized : Part → Prop
  | .element .. => True
  | .window _ _ l h ys => ys.length = h - l

structure Patch where
  root : Nat
  formal : Nat
  part : Part
  asSlice : Bool := true

def Patch.loan (w : Patch) : Loan :=
  ⟨w.formal,⟨w.root,[w.part.projection]⟩,true,
    match w.part with | .element .. => false | .window .. => w.asSlice⟩

def Patch.Matches (w : Patch) (s out : Frame) :=
  w.part.Indices s ∧ out w.formal = some w.part.result ∧ w.part.Sized

def Patch.hit (w : Patch) (i k : Nat) :=
  i = w.root ∧ w.part.lo ≤ k ∧ k < w.part.hi

def Separated (a b : Patch) :=
  ∀ i k, a.hit i k → ¬b.hit i k

def pack (cap : Option Nat) (xs : List Value) : Value :=
  match cap with
  | none => .array xs
  | some n => .vector xs n

def get (s : Frame) (i k : Nat) : Option Value :=
  match s i with
  | some (.array xs) | some (.vector xs _) => xs[k]?
  | _ => none

/-- The entry frame determines the untouched scalar slots, the sequence
    lengths and every vector capacity. -/
structure Shape (s t : Frame) : Prop where
  same : ∀ i, (∀ cap xs, s i ≠ some (pack cap xs)) → t i = s i
  size : ∀ i cap xs, s i = some (pack cap xs) →
    ∃ ys, t i = some (pack cap ys) ∧ ys.length = xs.length

structure Applied (ws : List Patch) (s t : Frame) : Prop where
  shape : Shape s t
  written : ∀ w ∈ ws, ∀ i k, w.hit i k → get t i k = w.part.contents[k - w.part.lo]?
  outside : ∀ i k, (∀ w ∈ ws, ¬w.hit i k) → get t i k = get s i k

def Ready (w : Patch) (s out : Frame) :=
  w.Matches s out ∧ ∃ cap xs, s w.root = some (pack cap xs) ∧
    w.part.lo ≤ w.part.hi ∧ w.part.hi ≤ xs.length

variable {a b w : Patch} {s t u out : Frame} {i k : Nat} {cap : Option Nat}
  {xs ys : List Value} {ws : List Patch}

theorem get_pack (source : s i = some (pack cap xs)) :
    get s i k = xs[k]? := by
  cases cap <;> simp [get,source,pack]

theorem pack_inj {other : Option Nat} (h : pack cap xs = pack other ys) :
    cap = other ∧ xs = ys := by
  cases cap <;> cases other <;> simp [pack] at h ⊢ <;> simp_all

theorem Shape.refl (s : Frame) : Shape s s :=
  ⟨fun _ _ => rfl,fun _ _ _ h => ⟨_,h,rfl⟩⟩

theorem Shape.trans (first : Shape s t) (last : Shape t u) : Shape s u := by
  constructor
  · intro i other
    have keep := first.same i other
    rw [last.same i (by rw [keep]; exact other),keep]
  · intro i cap xs source
    obtain ⟨ys,read,len⟩ := first.size i cap xs source
    obtain ⟨zs,written,still⟩ := last.size i cap ys read
    exact ⟨zs,written,still.trans len⟩

theorem Shape.indices (shape : Shape s t) (i : Nat) : index t i = index s i := by
  by_cases other : ∀ cap xs, s i ≠ some (pack cap xs)
  · simp [index,shape.same i other]
  · obtain ⟨cap,xs,read⟩ : ∃ cap xs, s i = some (pack cap xs) := by
      exact Classical.byContradiction fun h => other (fun c vs eq => h ⟨c,vs,eq⟩)
    obtain ⟨ys,written,_⟩ := shape.size _ _ _ read
    cases cap <;> simp [index,read,written,pack]

theorem Shape.replace (read : s i = some (pack cap xs)) (len : ys.length = xs.length) :
    Shape s (setSlot s i (some (pack cap ys))) := by
  constructor
  · intro j other
    exact slot_frame _ _ (fun eq => other _ _ (eq ▸ read))
  · intro j c vs old
    by_cases eq : j = i
    · subst j
      obtain ⟨rfl,rfl⟩ := pack_inj (Option.some.inj (read.symm.trans old))
      exact ⟨ys,if_pos rfl,len⟩
    · exact ⟨vs,(slot_frame _ _ eq).trans old,rfl⟩

theorem Ready.again (h : Ready w s out) (shape : Shape s t) : Ready w t out := by
  obtain ⟨⟨indices,returned,size⟩,c,vs,read,ord,bound⟩ := h
  obtain ⟨us,next,len⟩ := shape.size _ _ _ read
  refine ⟨⟨?_,returned,size⟩,c,us,next,ord,by rwa [len]⟩
  cases part : w.part with
  | element =>
    rw [part] at indices
    exact (shape.indices _).trans indices
  | window =>
    rw [part] at indices
    exact ⟨(shape.indices _).trans indices.1,(shape.indices _).trans indices.2⟩

theorem Applied.unique (left : Applied ws s t) (right : Applied ws s u) : t = u := by
  funext i
  by_cases other : ∀ cap xs, s i ≠ some (pack cap xs)
  · rw [left.shape.same i other,right.shape.same i other]
  obtain ⟨cap,xs,read⟩ : ∃ cap xs, s i = some (pack cap xs) :=
    Classical.byContradiction fun h => other (fun c vs eq => h ⟨c,vs,eq⟩)
  obtain ⟨ys,first,_⟩ := left.shape.size _ _ _ read
  obtain ⟨zs,last,_⟩ := right.shape.size _ _ _ read
  have same : ys = zs := by
    apply List.ext_getElem?
    intro k
    rw [← get_pack first,← get_pack last]
    by_cases free : ∀ w ∈ ws, ¬w.hit i k
    · rw [left.outside i k free,right.outside i k free]
    obtain ⟨w,mem,hit⟩ : ∃ w ∈ ws, w.hit i k :=
      Classical.byContradiction fun h => free (fun w mem hit => h ⟨w,mem,hit⟩)
    rw [left.written w mem i k hit,right.written w mem i k hit]
  rw [first,last,same]

theorem Applied.cons (first : Applied [w] s t) (rest : Applied ws t u)
    (apart : ∀ x ∈ ws, Separated w x) : Applied (w :: ws) s u := by
  refine ⟨first.shape.trans rest.shape,?_,?_⟩
  · intro x member i k hit
    rcases List.mem_cons.mp member with rfl | h
    · rw [rest.outside i k (fun y hy => apart y hy i k hit)]
      exact first.written _ List.mem_cons_self _ _ hit
    · exact rest.written _ h _ _ hit
  · intro i k outside
    rw [rest.outside i k (fun x h => outside x (List.mem_cons_of_mem _ h))]
    apply first.outside
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact outside _ List.mem_cons_self

end Makoto.S1.Loans.Regions
