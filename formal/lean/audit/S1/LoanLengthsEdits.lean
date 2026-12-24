import LoanLengthsStore

/-! State-free certification of finite sequences of bounds tests and
byte stores. Occupancy and SSA versions are propagated by the checker.
The execution theorem covers every state with the declared entry shape. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Edit where
  site : Nat
  write : Nat
  place : Place
  slot : Nat
  position : Nat
  value : UInt8
  ticket : Ticket

def Edit.op (e : Edit) := Op.index e.slot e.position
def Edit.check (e : Edit) := e.op.cmd e.place
def Edit.element (e : Edit) := indexed e.place e.slot
def Edit.store (e : Edit) := Local.assign e.element (.const (octet e.value))

def instructions : List Edit → Regions.Core.Locals
  | [] => []
  | e :: rest => (e.site,e.check) :: (e.write,e.store) :: instructions rest

abbrev Domain := Nat → Bool

def inputs (f : Proc) : Domain := fun i => f.parameters.contains i

def extend (live : Domain) (e : Edit) : Domain := fun i => if i = e.slot then true else live i

def Edit.shape (ts : Table) (f : Proc) (live : Domain) (e : Edit) :=
  live e.place.root && e.op.space f live && writable f.formals e.place.root &&
    decide (project ts f.slots e.element = some (.Int .U8))

def Edit.pass (ts : Table) (f : Proc) (σ : Scope) (live : Domain) (e : Edit) :=
  e.shape ts f live && (e.op.admit ts f σ e.site e.place e.ticket).isSome

def screen (ts : Table) (f : Proc) : Scope → Domain → List Edit → Bool
  | _,_,[] => true
  | σ,live,e::rest => e.pass ts f σ live &&
    screen ts f (σ.bump e.place.root) (extend live e) rest

/-- Readback concerns the value at the individual write. A later
instruction may overwrite it, even through exactly the same field. -/
structure Done (id : Nat) (e : Edit) (s u : Frame) : Prop where
  checked : execute ⟨id,e.site⟩ s e.check = .ok (e.op.stage s)
  written : execute ⟨id,e.write⟩ (e.op.stage s) e.store = .ok u
  lookup : Readback u e.element (octet e.value)
  index : S1.index u e.slot = some e.position
  frame : ∀ j, j ≠ e.place.root → j ≠ e.slot → u j = s j

inductive History (id : Nat) : List Edit → Frame → Frame → Prop
  | nil {s} : History id [] s s
  | cons {s t u e es} : Done id e s t → History id es t u → History id (e::es) s u

variable {ts : Table} {f : Proc} {σ : Scope} {s u : Frame} {e : Edit}
  {es : List Edit} {id : Nat} {live : Domain}

theorem startOccupied {d : World} (ok : Starts d f s) : occupied s = inputs f := by
  funext i
  by_cases mem : i ∈ f.parameters
  · obtain ⟨x,h⟩ := ok.live i mem
    simp [occupied,inputs,h,mem]
  · simp [occupied,inputs,ok.vacant i mem,mem]

theorem performed (ok : e.pass ts f σ live = true)
    (valid : Valid ts f.slots s) (domain : occupied s = live) (id : Nat) :
    ∃ u, advance ts f.slots f.formals s e.check = some (e.op.stage s) ∧
      advance ts f.slots f.formals (e.op.stage s) e.store = some u ∧
      Valid ts f.slots u ∧ occupied u = extend live e ∧ Done id e s u := by
  subst live
  simp only [Edit.pass,Edit.shape,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨source,space⟩,free⟩,typed⟩,⟨⟨⟩,receipt⟩⟩ := ok
  have first := staged receipt valid source space
  obtain ⟨step1,after,_⟩ := step valid first ⟨id,e.site⟩
  obtain ⟨l,_,shape,_,selected⟩ := sourceFacts receipt
  have bound : e.position < l.width := selected.fits
  have access : occupied (e.op.stage s) = extend (occupied s) e := by
    funext j
    simp only [occupied,Edit.op,Op.stage,setSlot,extend]
    split <;> rfl
  simp [Edit.op,Op.space,vacant,occupied] at space
  have different : e.slot ≠ e.place.root := by
    intro shared
    have empty : s e.place.root = none := shared ▸ space.1.1.1
    simp [occupied,empty] at source
  have number : S1.index (e.op.stage s) e.slot = some e.position := by
    simp [S1.index,Edit.op,Op.stage,natValue,Value.num,setSlot,space.2,guard]
  have still : occupied (e.op.stage s) e.place.root = true := by
    rw [access,extend,if_neg (Ne.symm different)]
    exact source
  obtain ⟨t,second,preserved,outside,readback⟩ :=
    store after shape still number bound different typed free e.value
  have run : advance ts f.slots f.formals (e.op.stage s) e.store = some t := second
  obtain ⟨step2,final,_⟩ := step after run ⟨id,e.write⟩
  refine ⟨t,first,run,final,preserved.trans access,step1,step2,readback,?_,?_⟩
  · unfold S1.index
    rw [outside e.slot different]
    exact number
  · intro j disjoint other
    exact (outside j disjoint).trans (slot_frame _ _ other)

theorem accepted (ok : screen ts f σ live es = true) (valid : Valid ts f.slots s)
    (domain : occupied s = live) (id : Nat) :
    ∃ t, scan ts f.slots f.formals (instructions es) s = some t ∧ History id es s t := by
  induction es generalizing σ live s with
  | nil => exact ⟨s,rfl,.nil⟩
  | cons e rest ih =>
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,seen,written,typed,post,done⟩ := performed first valid domain id
    obtain ⟨u,complete,history⟩ := ih more typed post
    refine ⟨_,?_,.cons done history⟩
    simp only [instructions,scan,seen,written,Option.bind,complete]

theorem untouched (h : History id es s u) {j : Nat}
    (free : ∀ e ∈ es, j ≠ e.place.root ∧ j ≠ e.slot) : u j = s j := by
  induction h with
  | nil => rfl
  | cons one rest ih =>
    obtain ⟨left,right⟩ := free _ List.mem_cons_self
    exact (ih fun e mem => free e (List.mem_cons_of_mem _ mem)).trans (one.frame _ left right)

end Makoto.S1.Loans.Nested.Borrow.Lengths
