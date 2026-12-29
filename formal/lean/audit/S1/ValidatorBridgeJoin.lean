import ValidatorBridgePlaceStore

/-! The validator's Init::merge and join. Rust keeps only the first
    hole for a place. Its mark is definite only if both paths agree.
    Keep separate evidence for actual checked indices and ranges.
    A retained length alone does not prove a successful bounds check. -/
namespace Makoto.S1.ValidatorBridge.Flow
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Hole := Place × Bool
abbrev Bound := Proj × Place × Option Nat

structure Init where
  whole : List Bool
  maybe : List Bool
  holes : List Hole
  variants : List (Place × Nat)
  lengths : List (Place × Nat)
  deriving DecidableEq

def live (a b : Init) (q : Place) : Bool :=
  ((List.zipWith (· && ·) a.whole b.whole)[q.localId]?).getD false

def add (a b : Init) (seen : List Hole) (h : Hole) : List Hole :=
  if live a b h.1 && !seen.any (fun e => e.1 == h.1) then
    seen ++ [(h.1,h.2 && a.holes.contains h && b.holes.contains h)]
  else seen

def Init.merge (a b : Init) : Init :=
  ⟨List.zipWith (· && ·) a.whole b.whole,List.zipWith (· || ·) a.maybe b.maybe,
   (a.holes ++ b.holes).foldl (add a b) [],a.variants.filter b.variants.contains,
   a.lengths.filter b.lengths.contains⟩

def join : Option Init → Option Init → Option Init
  | none,x | x,none => x
  | some a,some b => some (a.merge b)

variable {a b : Init} {q : Place} {xs acc : List Hole} {mark : Bool}

private theorem grows (mem : (q,mark) ∈ acc) :
    (q,mark) ∈ xs.foldl (add a b) acc := by
  induction xs generalizing acc with
  | nil => exact mem
  | cons e xs ih =>
    apply ih
    unfold add
    split
    · exact List.mem_append_left _ mem
    exact mem

private theorem collected (mem : (q,mark) ∈ xs) (ok : live a b q = true) :
    ∃ k, (q,k) ∈ xs.foldl (add a b) acc := by
  induction xs generalizing acc with
  | nil => contradiction
  | cons e xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp only [List.foldl_cons,add,ok,Bool.true_and]
      split
      · exact ⟨_,grows (List.mem_append_right _ (.head _))⟩
      · rename_i hit
        have prior : acc.any (fun e => e.1 == q) = true := by
          cases h : acc.any (fun e => e.1 == q) with
          | false => exact False.elim (hit (by rw [h]; rfl))
          | true => rfl
        obtain ⟨⟨_,d⟩,inside,eq⟩ := List.any_eq_true.mp prior
        simp only [beq_iff_eq] at eq
        subst q
        exact ⟨d,grows inside⟩
    exact ih tail

private theorem sure (mem : (q,true) ∈ xs.foldl (add a b) acc) :
    (q,true) ∈ acc ∨ ((q,true) ∈ a.holes ∧ (q,true) ∈ b.holes) := by
  induction xs generalizing acc with
  | nil => exact .inl mem
  | cons e xs ih =>
    rcases ih mem with prior|both
    · unfold add at prior
      split at prior
      · rcases List.mem_append.mp prior with old|fresh
        · exact .inl old
        rcases e with ⟨r,flag⟩
        simp only [List.mem_singleton,Prod.mk.injEq,Bool.true_eq,Bool.and_eq_true,
          List.contains_iff_mem] at fresh
        obtain ⟨rfl,⟨rfl,left⟩,right⟩ := fresh
        exact .inr ⟨left,right⟩
      exact .inl prior
    exact .inr both

theorem present (inside : (q,mark) ∈ a.holes ∨ (q,mark) ∈ b.holes) (ok : live a b q = true) :
    ∃ k, (q,k) ∈ (a.merge b).holes :=
  collected (List.mem_append.mpr inside) ok

theorem definite (mem : (q,true) ∈ (a.merge b).holes) :
    (q,true) ∈ a.holes ∧ (q,true) ∈ b.holes :=
  (sure (xs := a.holes ++ b.holes) (acc := []) (a := a) (b := b) mem).resolve_left (by simp)

def supported (ls : List (Place × Nat)) : Bound → Bool
  | (_,_,some _) => true
  | (.Index i,p,none) => ls.contains (p,i)
  | (.Range i j,p,none) => ls.contains (p,i) && ls.contains (p,j)
  | _ => false

theorem supports (z : Bound) : supported (a.merge b).lengths z = true ↔
    supported a.lengths z = true ∧ supported b.lengths z = true := by
  rcases z with ⟨proj,r,size⟩
  cases size <;> cases proj <;> simp [Init.merge,supported]
  exact and_and_and_comm

structure Frame where
  state : Init
  checks : List Bound

def Frame.view (x : Frame) : Static.St :=
  ⟨x.state.whole,x.state.maybe,x.state.holes,x.state.variants,
   x.checks.filter (supported x.state.lengths)⟩

def Frame.merge (x y : Frame) : Frame :=
  ⟨x.state.merge y.state,x.checks.filter y.checks.contains⟩

variable {x y t : Frame} {p : Schema.Program} {f : Func} {s : Store}

theorem checked (z : Bound) : z ∈ (x.merge y).view.index ↔
    z ∈ x.view.index ∧ z ∈ y.view.index := by
  simp only [Frame.view,Frame.merge,List.mem_filter,List.contains_iff_mem,supports]
  exact and_and_and_comm

/-- A concrete store on either branch satisfies the merged state. -/
theorem branch (edge : t = x ∨ t = y) : Static.Sub p f t.view (x.merge y).view := by
  intro store m
  refine ⟨m.size,m.typed,?_,?_,?_,?_,?_⟩
  · intro i v pi z whole slot found empty
    have both := Static.zipWhole whole
    have ok : t.view.isWhole i = true := by rcases edge with rfl|rfl; exact both.1; exact both.2
    obtain ⟨⟨q,k⟩,mem,rfl,path,w,walk,h⟩ := m.full i v pi z ok slot found empty
    have inside : (q,k) ∈ x.state.holes ∨ (q,k) ∈ y.state.holes := by
      rcases edge with rfl|rfl; exact .inl mem; exact .inr mem
    obtain ⟨d,hit⟩ := present inside whole
    exact ⟨(q,d),hit,rfl,path,w,walk,h⟩
  · intro i v may
    apply m.none
    have both := Static.zipMay may
    rcases edge with rfl|rfl; exact both.1; exact both.2
  · intro q v pi z mem
    apply m.clean
    have both := definite (a := x.state) (b := y.state) mem
    rcases edge with rfl|rfl; exact both.1; exact both.2
  · intro q k mem
    apply m.fact
    change (q,k) ∈ x.state.variants.filter y.state.variants.contains at mem
    rw [List.mem_filter,List.contains_iff_mem] at mem
    rcases edge with rfl|rfl; exact mem.1; exact mem.2
  · intro d q n mem
    apply m.index
    have both := checked _ |>.mp mem
    rcases edge with rfl|rfl; exact both.1; exact both.2

def combine : Option Frame → Option Frame → Option Frame
  | none,z | z,none => z
  | some l,some r => some (l.merge r)

theorem projects (l r : Option Frame) :
    (combine l r).map Frame.state = join (l.map Frame.state) (r.map Frame.state) := by
  cases l <;> cases r <;> rfl

theorem combined {l r : Option Frame} (edge : l = some t ∨ r = some t) :
    ∃ z, combine l r = some z ∧ Static.Sub p f t.view z.view := by
  rcases edge with rfl|rfl
  · cases r with
    | none => exact ⟨_,rfl,.refl⟩
    | some _ => exact ⟨_,rfl,branch (.inl rfl)⟩
  · cases l with
    | none => exact ⟨_,rfl,.refl⟩
    | some _ => exact ⟨_,rfl,branch (.inr rfl)⟩

theorem folded (xs : List (Option Frame)) (first : Option Frame) :
    (xs.foldl combine first).map Frame.state =
      (xs.map (Option.map Frame.state)).foldl join (first.map Frame.state) := by
  induction xs generalizing first with
  | nil => rfl
  | cons e xs ih => simp only [List.foldl_cons,List.map_cons,ih,projects]

theorem exitPath {xs : List (Option Frame)} {first : Option Frame}
    (edge : first = some t ∨ some t ∈ xs) :
    ∃ z, xs.foldl combine first = some z ∧ Static.Sub p f t.view z.view := by
  induction xs generalizing first t with
  | nil => exact ⟨t,edge.resolve_right (by simp),.refl⟩
  | cons e xs ih =>
    rcases edge with eq|mem
    · obtain ⟨v,hit,step⟩ := combined (r := e) (p := p) (f := f) (.inl eq)
      obtain ⟨z,endAt,below⟩ := ih (.inl hit)
      exact ⟨z,endAt,step.trans below⟩
    rcases List.mem_cons.mp mem with rfl|tail
    · obtain ⟨v,hit,step⟩ := combined (l := first) (t := t) (p := p) (f := f) (.inr rfl)
      obtain ⟨z,endAt,below⟩ := ih (.inl hit)
      exact ⟨z,endAt,step.trans below⟩
    exact ih (.inr tail)

/-- Fold the same optional branch exits as the validator. Every concrete
    store from a reachable input models the resulting state, with the
    checked bounds common to all reachable exits. -/
theorem result {xs : List (Option Frame)} (edge : some t ∈ xs)
    (model : Static.Models p f t.view s) :
    ∃ z, xs.foldl combine none = some z ∧
      (xs.map (Option.map Frame.state)).foldl join none = some z.state ∧
      Static.Models p f z.view s := by
  obtain ⟨z,done,weaker⟩ := exitPath (first := none) (p := p) (f := f) (.inr edge)
  have eq := folded xs none
  rw [done] at eq
  exact ⟨z,done,eq.symm,weaker s model⟩

variable {exits : List (Option Frame)} {z : Frame} {ty : Ty} {o : Operand} {u : Static.St}

theorem atExit (edge : some t ∈ exits) (computed : exits.foldl combine none = some z)
    (model : Static.Models p f t.view s) : Static.Models p f z.view s := by
  obtain ⟨w,done,_,out⟩ := result edge model
  rw [computed] at done
  exact Option.some.inj done ▸ out

/-- The path checker may now read the joined store without a separate
    lookup premise for every incoming branch. -/
theorem loaded (edge : some t ∈ exits) (computed : exits.foldl combine none = some z)
    (model : Static.Models p f t.view s) (types : Static.place p f z.view q = some ty)
    (ready : Paths.ready z.view q = true) : ∃ x, load s q = some x ∧ Static.Has p false ty x :=
  Paths.loaded (atExit edge computed model) types ready

/-- A write accepted at the common continuation can run on any
    predecessor store and produces the checked post-state. -/
theorem assigned (edge : some t ∈ exits) (computed : exits.foldl combine none = some z)
    (model : Static.Models p f t.view s) (ok : Paths.check p f z.view q o = some u) :
    ∃ r, perform f s (.Assign q o) = .ok {data := r} ∧ Static.Models p f u r :=
  Paths.performed (atExit edge computed model) ok

#print axioms atExit
#print axioms loaded
#print axioms assigned
#print axioms result
#print axioms projects
#print axioms combined
#print axioms folded
#print axioms exitPath
#print axioms present
#print axioms definite
#print axioms supports
#print axioms checked
#print axioms branch
end Makoto.S1.ValidatorBridge.Flow
