import HostWindowRows

/-! Rules for a temporary file handle, counted transfers, a byte outside
    each end of a one-byte write, and a scalar equality helper. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Reply where
  status : Term
  result : Term
  saved : Term

def error (s : Term) := ((Term.int (-4095)).le s).and (s.le (.int (-1)))

def handle (x : Reply) : Rule :=
  ⟨[.bin .or (error x.status) (.bin .ge x.status (.int 1)),
     x.result.eq x.status,x.saved.eq x.result],x.saved.ne (.int 0)⟩

def counted (x : Reply) (n : Nat) (both : Bool) : Rule :=
  let upper := x.saved.le (.int n)
  ⟨[.bin .or (error x.status) (((Term.int 0).le x.status).and (x.status.le (.int n))),
     x.result.eq x.status,x.saved.eq x.result],
   if both then (Term.bin .ge x.saved (.int (-4095))).and upper else upper⟩

def close (x : Reply) : Rule :=
  ⟨[.bin .or (error x.status) (x.status.eq (.int 0)),
     x.result.eq x.status,x.saved.eq x.result],x.saved.le (.int 0)⟩

theorem handleValid (x : Reply) : Valid (handle x) := by
  intro p m ρ all
  simp only [handle,error,Term.le,Term.and,Term.eq,Term.ne,List.forall_mem_cons,
    Term.holdsAnd,Term.holdsOr,Term.holdsLe,Term.holdsGe,Term.holdsEq,Term.holdsNe,
    Term.valInt,Image.numInt] at all ⊢
  obtain ⟨range,first,last,_⟩ := all
  rw [last,first]
  intro eq
  rw [eq,Image.numInt] at range
  omega

theorem countedValid (x : Reply) (n : Nat) (both : Bool) : Valid (counted x n both) := by
  intro p m ρ all
  simp only [counted,error,Term.le,Term.and,Term.eq,List.forall_mem_cons,
    Term.holdsAnd,Term.holdsOr,Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at all
  obtain ⟨range,first,last,_⟩ := all
  cases both <;> simp [counted,Term.le,Term.and,last,first] <;> omega

theorem closeValid (x : Reply) : Valid (close x) := by
  intro p m ρ all
  simp only [close,error,Term.le,Term.and,Term.eq,List.forall_mem_cons,
    Term.holdsAnd,Term.holdsOr,Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨range,first,last,_⟩ := all
  rw [last,first]
  rcases range with fail | success
  · omega
  · simp [success]

structure Frame where
  before : Term
  destination : Term
  written : Term
  after : Term
  fill : Term

def endAt : Term := .bin .add (.int 1) (.int 1)
def inside (x : Frame) : Term :=
  ((Term.int 0).le (.int 1)).and (((Term.int 1).le endAt).and (endAt.le x.before.len))

def preserved (x : Frame) : Rule :=
  ⟨[x.before.eq (.fill 3 x.fill),
     (inside x).imp (x.written.len.eq (.bin .sub endAt (.int 1))),
     (inside x).imp (x.destination.eq (.splice x.before (.int 1) endAt x.written)),
     x.after.eq x.destination],
   ((atByte x.after (.int 0)).eq x.fill).and ((atByte x.after (.int 2)).eq x.fill)⟩

def index (x : Frame) (n : Fin 3) : Rule :=
  let bound := (Term.int n.val).lt x.after.len
  ⟨[x.before.eq (.fill 3 x.fill), x.destination.len.eq x.before.len,x.after.eq x.destination],
    if n.val = 1 then bound else ((Term.int 0).le (.int n.val)).and bound⟩

private theorem intEq {n m : Int} : Image.int n = Image.int m ↔ n = m := by simp [Image.int]

theorem indexValid (x : Frame) (n : Fin 3) : Valid (index x n) := by
  intro p m ρ all
  simp only [index,Term.eq,List.forall_mem_cons,Term.holdsEq,Term.valLen,intEq] at all
  obtain ⟨initial,same,result,_⟩ := all
  rw [initial,Term.valFill,Image.childrenNode,List.length_replicate] at same
  have lt := n.isLt
  unfold index
  dsimp only
  split <;> simp [Term.lt,Term.and,Term.le,result] <;> omega

theorem preservedValid (x : Frame) : Valid (preserved x) := by
  intro p m ρ all
  simp only [preserved,List.forall_mem_cons,Term.imp,Term.eq,Term.holdsImp,Term.holdsEq] at all
  obtain ⟨initial,size,write,result,_⟩ := all
  have safe : (inside x).holds p ρ := by
    simp [inside,Term.and,Term.le,endAt,numeric,initial]
  specialize size safe
  specialize write safe
  simp [endAt,numeric] at size
  obtain ⟨a,one⟩ : ∃ a, (x.written.val p ρ).children = [a] :=
    List.length_eq_one_iff.mp (by omega)
  simp only [preserved,Term.and,Term.eq,Term.holdsAnd,Term.holdsEq,atByte,Term.valGet,
    result,write,Term.valSplice,initial,Term.valFill,Image.childrenNode,one]
  exact ⟨rfl,rfl⟩

def compare (arg result literal : Term) : Rule :=
  ⟨[result.eq (.test false (arg.eq literal))],.bin .iff (result.eq .yes) (arg.eq literal)⟩

theorem compareValid (arg result literal : Term) : Valid (compare arg result literal) := by
  intro p m ρ all
  have eq := all _ (List.mem_cons_self ..)
  simp only [Term.eq,Term.holdsEq,Term.valTest] at eq
  simp only [compare,Term.holdsIff,Term.eq,Term.holdsEq,eq]
  exact judgedYes

structure Layout where
  temporary : Reply
  writing : Reply
  reading : Reply
  closing : Reply
  frame : Frame

def files : Layout :=
  let status := fun a b c => Reply.mk (signed a) (signed b) (signed c)
  let buf := fun i => Term.var (.free i (.Array (.Int .U8) 3))
  ⟨status 0 1 2,status 6 7 8,status 9 13 14,status 15 16 17,
    ⟨buf 5,bytes 10,bytes 11,buf 12,.int 7⟩⟩

def rules (x : Layout) : List Rule :=
  [handle x.temporary,counted x.writing 1 false,counted x.reading 1 true,
   index x.frame 0,index x.frame 2,preserved x.frame,close x.closing,index x.frame 1]

def expected : Rule := compare (.var (.free 0 (.Int .U8))) (.var (.free 1 .Bool)) (.int 37)

def accepts (x : Layout) (g : Obligation) : Bool := (rules x).any (applies g)

theorem justified {x : Layout} {r : Rule} (mem : r ∈ rules x) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact handleValid _ | exact countedValid _ _ _ | exact indexValid _ _ |
    exact preservedValid _ | exact closeValid _

theorem satisfies {p : Schema.Program} [Meaning] {r : Rule} {g : Obligation}
    (proof : Valid r) (yes : applies g r = true) : g.Valid p := by
  simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  intro ρ _ hyps
  rw [← yes.1]
  exact proof p ρ fun t mem => hyps _ (yes.2 t mem)

theorem valid {p : Schema.Program} [Meaning] {g : Obligation} {x : Layout}
    (ok : accepts x g = true) : g.Valid p := by
  obtain ⟨r,mem,yes⟩ := (List.any_eq_true ..).mp ok
  exact satisfies (justified mem) yes

theorem expectedValid {p : Schema.Program} [Meaning] {g : Obligation}
    (ok : applies g expected = true) : g.Valid p :=
  satisfies (compareValid _ _ _) ok

#print axioms valid
#print axioms expectedValid
end Makoto.S1.HostLive.StaticFlow.FilesRows
