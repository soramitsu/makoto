import HostWindowRows

/-! At the two joins of the short-circuit expression, taking the
    continuation excludes each earlier negative credential length.
    Use those branch facts for the casts and use the callee's slice
    postcondition for the upper endpoint of each loan. -/
namespace Makoto.S1.HostLive.StaticFlow.UpgradeRows
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def status (t : Term) := ((Term.int (-4095)).le t).and (t.le (.int 0))

def returned (a b : Term) : Rule :=
  ⟨[.bin .or (((Term.int (-4095)).le a).and (a.le (.int (-1)))) (a.eq (.int 0)),b.eq a],status b⟩

theorem returnedValid (a b : Term) : Valid (returned a b) := by
  intro p m ρ all
  simp only [returned,status,List.forall_mem_cons,Term.and,Term.le,Term.eq,Term.holdsOr,
    Term.holdsAnd,Term.holdsEq,Term.holdsLe,Term.valInt,Image.numInt] at all ⊢
  obtain ⟨range,eq,_⟩ := all
  rw [eq]
  rcases range with low | zero
  · omega
  · simp [zero]

def flag (n : Nat) : Term := .var (.free n .Bool)
def size (n : Nat) : Term := .var (.free n (.Int .Usize))
def test (t : Term) := Term.test false (t.lt (.int 0))

structure Join where
  left : Term
  yes : Term
  right : Term
  no : Term
  result : Term

def early (x : Join) : List Term :=
  let pos := x.left.eq .yes
  [.bin .or pos (x.left.eq .no),pos.imp (x.yes.eq .yes),pos.imp (x.result.eq x.yes)]

def late (x : Join) (t : Term) : List Term :=
  let neg := x.left.eq .no
  [neg.imp (x.right.eq (test t)),neg.imp (x.no.eq x.right),neg.imp (x.result.eq x.no)]

section
variable {p : Schema.Program} [Meaning] {ρ : Valuation}

private theorem earlier {x : Join} (all : ∀ h ∈ early x, h.holds p ρ)
    (out : x.result.val p ρ = Image.bool false) : x.left.val p ρ = Image.bool false := by
  simp only [early,List.forall_mem_cons,Term.imp,Term.eq,Term.holdsImp,Term.holdsEq,Term.holdsOr] at all
  obtain ⟨branch,yes,copy,_⟩ := all
  rcases branch with on | off
  · rw [copy on,yes on] at out
    simp [Term.yes,Image.bool] at out
  · exact off

private theorem nonnegative {t : Term} (eq : (test t).val p ρ = Image.bool false) :
    0 ≤ (t.val p ρ).num := by
  apply Int.le_of_not_gt
  intro negative
  have yes : (t.lt (.int 0)).holds p ρ := negative
  have truth := (judgedYes.mpr yes)
  rw [test,Term.valTest] at eq
  rw [eq] at truth
  simp [Image.yes,Image.bool] at truth

private theorem later {x : Join} {t : Term} (all : ∀ h ∈ late x t, h.holds p ρ)
    (out : x.result.val p ρ = Image.bool false) (left : x.left.val p ρ = Image.bool false) :
    0 ≤ (t.val p ρ).num := by
  simp only [late,List.forall_mem_cons,Term.imp,Term.eq,Term.holdsImp,Term.holdsEq] at all
  obtain ⟨check,alias,copy,_⟩ := all
  change x.left.val p ρ = Term.no.val p ρ at left
  rw [copy left,alias left,check left] at out
  exact nonnegative out

private theorem convert {t : Term} (low : 0 ≤ (t.val p ρ).num)
    (bound : (t.range .I64).holds p ρ) : (t.range .Usize).holds p ρ := by
  rw [rangeHolds] at bound ⊢
  simp [Data.inRange,Data.bits,Data.signed] at bound ⊢
  omega

end

def castOne (a b : Join) (t : Term) : Rule :=
  ⟨[t.range .I64,a.left.eq (test t),b.result.eq .no] ++ early a ++ early b,t.range .Usize⟩

def castTwo (a b : Join) (t : Term) : Rule :=
  ⟨[t.range .I64,b.result.eq .no] ++ early a ++ early b ++ late a t,t.range .Usize⟩

def castThree (b : Join) (t : Term) : Rule :=
  ⟨[t.range .I64,b.result.eq .no] ++ early b ++ late b t,t.range .Usize⟩

theorem castOneValid (a b : Join) (t : Term) (linked : a.result = b.left) :
    Valid (castOne a b t) := by
  intro p m ρ all
  simp only [castOne,List.mem_append,or_imp,forall_and,List.forall_mem_cons,
    Term.eq,Term.holdsEq] at all
  obtain ⟨⟨⟨bound,check,out,_⟩,first⟩,second⟩ := all
  have mid := earlier second out
  rw [← linked] at mid
  have no := earlier first mid
  rw [check] at no
  exact convert (nonnegative no) bound

theorem castTwoValid (a b : Join) (t : Term) (linked : a.result = b.left) :
    Valid (castTwo a b t) := by
  intro p m ρ all
  simp only [castTwo,List.mem_append,or_imp,forall_and,List.forall_mem_cons,
    Term.eq,Term.holdsEq] at all
  obtain ⟨⟨⟨⟨bound,out,_⟩,first⟩,second⟩,right⟩ := all
  have mid := earlier second out
  rw [← linked] at mid
  exact convert (later right mid (earlier first mid)) bound

theorem castThreeValid (b : Join) (t : Term) : Valid (castThree b t) := by
  intro p m ρ all
  simp only [castThree,List.mem_append,or_imp,forall_and,List.forall_mem_cons,
    Term.eq,Term.holdsEq] at all
  obtain ⟨⟨⟨bound,out,_⟩,first⟩,right⟩ := all
  exact convert (later right out (earlier first out)) bound

def lower (i : Term) : Rule := ⟨[i.range .Usize],(Term.int 0).le i⟩

theorem lowerValid (i : Term) : Valid (lower i) := by
  intro p m ρ all
  have ok := rangeHolds.mp (all _ (List.mem_cons_self ..))
  simp [Data.inRange,Data.bits,Data.signed] at ok
  exact ok.1

structure Credential where
  status : Term
  buffer : Term
  after : Term
  temp : Term
  result : Term

def upper (x : Credential) (i : Term) : Rule :=
  ⟨[.bin .or (x.status.eq (.int (-22))) (((Term.int 0).le x.status).and (x.status.le x.buffer.len)),
     x.after.eq x.buffer,x.temp.eq x.status,x.result.eq x.temp,i.eq x.result],i.le x.after.len⟩

theorem upperValid (x : Credential) (i : Term) : Valid (upper x i) := by
  intro p m ρ all
  simp only [upper,List.forall_mem_cons,Term.eq,Term.and,Term.le,Term.holdsEq,Term.holdsOr,
    Term.holdsAnd,Term.holdsLe,Term.valLen,Image.numInt] at all ⊢
  obtain ⟨range,buf,temp,result,cast,_⟩ := all
  rw [cast,result,temp,buf]
  rcases range with missing | within
  · rw [missing,Term.valInt,Image.numInt]
    omega
  · exact within.2

def one : Join := ⟨flag 29,flag 30,flag 31,flag 32,flag 33⟩
def two : Join := ⟨flag 33,flag 34,flag 35,flag 36,flag 37⟩

def item (j : Nat) : Credential :=
  ⟨signed j,bytes (j+1),.var (.free (j+2) (.Array (.Int .U8) 4096)),signed (j+3),signed (j+4)⟩

def rules : List Rule :=
  [returned (signed 5) (signed 6),returned (signed 9) (signed 10),⟨[],status (.int (-22))⟩,
   castOne one two (signed 18),lower (size 43),upper (item 14) (size 43),
   returned (signed 46) (signed 47),
   castOne one two (signed 18),lower (size 54),upper (item 14) (size 54),
   castTwo one two (signed 23),lower (size 57),upper (item 19) (size 57),
   castThree two (signed 28),lower (size 60),upper (item 24) (size 60),
   returned (signed 63) (signed 64)]

theorem justified {r : Rule} (mem : r ∈ rules) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact returnedValid _ _
    | exact lowerValid _
    | exact upperValid _ _
    | exact castOneValid _ _ _ rfl
    | exact castTwoValid _ _ _ rfl
    | exact castThreeValid _ _
    | intro p m ρ _; simp [status,Term.and,Term.le]

#print axioms justified
end Makoto.S1.HostLive.StaticFlow.UpgradeRows
