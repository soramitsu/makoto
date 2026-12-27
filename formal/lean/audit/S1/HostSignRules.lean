import HostLocalRules

/-! The caller uses a short and a long buffer. The postconditions fix
    the status range and preserve the observed bytes outside the write.
    These rules require no facts about the host observation itself. -/
namespace Makoto.S1.HostLive.StaticFlow.SignRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Frame where
  before : Term
  output : Term
  after : Term
  size : Nat
  fill : Term

structure Reply where
  status : Term
  saved : Term
  result : Term

def Frame.start (x : Frame) := x.before.eq (.fill x.size x.fill)
def Frame.same (x : Frame) := x.output.len.eq x.before.len

def first (a fill : Term) (n : Nat) : Rule :=
  ⟨[a.eq (.fill n fill)],(Term.int 0).lt a.len⟩

theorem firstValid (a fill : Term) (n : Nat) (positive : 0 < n) : Valid (first a fill n) := by
  intro p m ρ all
  have init := all _ (List.mem_cons_self ..)
  simp only [Term.eq,Term.holdsEq] at init
  simp [first,Term.lt,init,positive]

def message : List Int := [97,98,99,45,117,110,117,115,101,100]

def precondition (n : Nat) (xs : Term) : Rule :=
  ⟨[],.bin .ge (.len (.node (.Array (.Int .U8) n) .list xs)) (.int 3)⟩

theorem preconditionValid (n : Nat) (xs : Term) (checked : LocalRules.count xs = some n)
    (long : 3 ≤ n) : Valid (precondition n xs) := by
  intro p m ρ _
  simp [precondition,LocalRules.counted (p := p) (ρ := ρ) checked]
  omega

def status (s : Reply) (width : Nat) : Rule :=
  ⟨[.bin .or (((Term.int (-4095)).le s.status).and (s.status.lt (.int 0))) (s.status.eq (.int width)),
     s.saved.eq s.status,s.result.eq s.saved],
    .bin .or (s.result.lt (.int 0)) (s.result.eq (.int width))⟩

theorem statusValid (s : Reply) (width : Nat) : Valid (status s width) := by
  intro p m ρ all
  simp only [status,List.forall_mem_cons,Term.lt,Term.and,Term.le,Term.eq,Term.holdsOr,
    Term.holdsAnd,Term.holdsEq,Term.holdsLt] at all ⊢
  obtain ⟨range,eq,last,_⟩ := all
  rw [last,eq]
  exact range.imp_left And.right

def short (x : Frame) (s : Reply) (width : Nat) : Rule :=
  ⟨[x.start,x.same,(x.output.len.lt (.int width)).imp (s.status.lt (.int 0)),
    s.saved.eq s.status,s.result.eq s.saved],s.result.lt (.int 0)⟩

private theorem sizeOfFrame {p : Schema.Program} [Meaning] {ρ : Valuation} {x : Frame}
    (start : x.start.holds p ρ) (same : x.same.holds p ρ) :
    (x.output.val p ρ).children.length = x.size := by
  simp only [Frame.start,Term.eq,Term.holdsEq] at start
  simp [Frame.same,Term.eq,start,Image.int] at same
  omega

theorem shortValid (x : Frame) (s : Reply) (width : Nat) (small : x.size < width) :
    Valid (short x s width) := by
  intro p m ρ all
  simp only [short,List.forall_mem_cons,Term.imp,Term.holdsImp] at all
  obtain ⟨init,same,bad,eq,last,_⟩ := all
  have size := sizeOfFrame init same
  specialize bad (by simp [Term.lt,size,small])
  simp only [Term.eq,Term.holdsEq,Term.lt,Term.holdsLt,short] at bad eq last ⊢
  rw [last,eq]
  exact bad

def index (x : Frame) (i : Nat) (point : Bool) : Rule :=
  ⟨[x.start,x.same,x.after.eq x.output],
    if point then ((Term.int 0).le (.int i)).and ((Term.int i).lt x.after.len)
    else (Term.int i).le x.after.len⟩

theorem indexValid (x : Frame) (i : Nat) (point : Bool) (inside : i < x.size) :
    Valid (index x i point) := by
  intro p m ρ all
  simp only [index,List.forall_mem_cons] at all
  obtain ⟨init,same,eq,_⟩ := all
  have size := sizeOfFrame init same
  rw [Term.eq,Term.holdsEq] at eq
  cases point <;> simp [index,Term.and,Term.le,Term.lt,eq,size] <;> omega

def preserved (x : Frame) (i : Nat) (guard : Term) : Rule :=
  let atI := fun t => atByte t (.int i)
  ⟨[x.start,x.same,x.after.eq x.output,guard.imp ((atI x.output).eq (atI x.before))],
    (atI x.after).eq x.fill⟩

theorem preservedValid (x : Frame) (i : Nat) (guard : Term) (inside : i < x.size)
    (test : ∀ (p : Schema.Program) [Meaning] (ρ : Valuation),
      (x.output.val p ρ).children.length = x.size → guard.holds p ρ) :
    Valid (preserved x i guard) := by
  intro p m ρ all
  simp only [preserved,List.forall_mem_cons,Term.imp,Term.holdsImp] at all
  obtain ⟨init,same,eq,kept,_⟩ := all
  specialize kept (test p ρ (sizeOfFrame init same))
  rw [Frame.start,Term.eq,Term.holdsEq] at init
  rw [Term.eq,Term.holdsEq] at eq
  simp only [preserved,Term.eq,Term.holdsEq,atByte,Term.valGet,eq] at kept ⊢
  rw [kept,init]
  simp [nth,inside]

def low : Frame :=
  ⟨.var (.free 4 (.Array (.Int .U8) 95)),bytes 6,.var (.free 7 (.Array (.Int .U8) 95)),95,.int 7⟩
def high : Frame :=
  ⟨.var (.free 10 (.Array (.Int .U8) 97)),bytes 12,.var (.free 13 (.Array (.Int .U8) 97)),97,.int 7⟩
def small : Term := ((Term.int 0).lt low.output.len).and (low.output.len.lt (.int 96))
def large : Term := .bin .gt high.output.len (.int 96)

def returned (z : Int) : Rule :=
  ⟨[],.bin .or ((Term.int z).eq (.int 0)) ((Term.int z).eq (.int 3))⟩

def rules : List Rule :=
  let pre := precondition 10 (Goal.chain (message.map Term.int))
  [first (.var (.free 0 (.Array (.Int .U8) 32))) (.int 0) 32,
   pre,short low ⟨signed 5,signed 8,signed 9⟩ 96,index low 0 true,preserved low 0 small,
   pre,status ⟨signed 11,signed 14,signed 15⟩ 96,index high 96 true,preserved high 96 large,
   returned 3,⟨[],(Term.int 0).le (.int 96)⟩,index high 96 false,returned 0]

theorem justified {r : Rule} (mem : r ∈ rules) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact firstValid _ _ _ (by decide)
  · exact preconditionValid _ _ (by decide) (by decide)
  · exact shortValid _ _ _ (by decide)
  · exact indexValid _ _ _ (by decide)
  · apply preservedValid _ _ _ (by decide)
    intro p m ρ size
    simp [small,Term.and,Term.lt,size]
    decide
  · exact preconditionValid _ _ (by decide) (by decide)
  · exact statusValid _ _
  · exact indexValid _ _ _ (by decide)
  · apply preservedValid _ _ _ (by decide)
    intro p m ρ size
    simp [large,size]
    decide
  · intro p m ρ _; simp [returned,Term.eq]
  · intro p m ρ _; simp [Term.le]
  · exact indexValid _ _ _ (by decide)
  · intro p m ρ _; simp [returned,Term.eq]

#print axioms justified
end Makoto.S1.HostLive.StaticFlow.SignRows
