import HostUpgradeRules

/-! Server-side lengths and statuses. Each mode reaches its own host
    reply, or a local credential failure. All three results must be in
    the same interval after the branches rejoin. -/
namespace Makoto.S1.HostLive.StaticFlow.ServeRows
open Schema Raw Full Goal WindowRows
open UpgradeRows (Join Credential flag size item castOne castTwo castThree lower upper)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def returned (z : Int) : Rule :=
  ⟨[],.bin .or ((Term.int z).eq (.int 0))
    (((Term.int 20).le (.int z)).and ((Term.int z).le (.int 26)))⟩

theorem returnedValid (z : Int) (inside : z = 0 ∨ 20 ≤ z ∧ z ≤ 26) : Valid (returned z) := by
  intro p m ρ _
  simpa [returned,Term.eq,Term.and,Term.le,Image.int] using inside

def error (t : Term) := ((Term.int (-4095)).le t).and (t.le (.int (-1)))
def response (t : Term) := Term.bin .or (error t) (t.eq (.int 0))

structure Result where
  reply : Term
  saved : Term
  localValue : Term

def branch (c d joined : Term) (x : Result) : List Term :=
  [c.imp (d.imp (response x.reply)),c.imp (d.imp (x.saved.eq x.reply)),
   c.imp (d.imp (x.localValue.eq x.saved)),c.imp (d.imp (joined.eq x.localValue))]

private theorem branchStatus [Meaning] {p : Schema.Program} {ρ : Valuation} {c d joined : Term} {x : Result}
    (all : ∀ h ∈ branch c d joined x, h.holds p ρ) (yes : c.holds p ρ) (ok : d.holds p ρ) :
    -4095 ≤ (joined.val p ρ).num ∧ (joined.val p ρ).num ≤ 0 := by
  simp only [branch,List.forall_mem_cons,Term.imp,Term.holdsImp,yes,ok,forall_const,
    Term.eq,Term.holdsEq] at all
  obtain ⟨tested,first,second,third,_⟩ := all
  rw [third,second,first]
  simp only [response,error,Term.holdsOr,Term.eq,Term.and,Term.le,Term.holdsEq,
    Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt] at tested
  rcases tested with fail | success
  · omega
  · simp [success]

structure Choice where
  failed : Term
  mode : Term
  localError : Term
  first : Result
  second : Result
  joined : Term
  saved : Term
  merged : Term
  final : Term

def status (x : Choice) : Rule :=
  let bad := x.failed.eq .yes
  let go := x.failed.eq .no
  let yes := x.mode.eq .yes
  let no := x.mode.eq .no
  ⟨[.bin .or bad go,bad.imp (x.localError.eq (.int (-22))),go.imp (.bin .or yes no),
    go.imp (x.saved.eq x.joined),bad.imp (x.merged.eq x.localError),go.imp (x.merged.eq x.saved),
    x.final.eq x.merged] ++ branch go yes x.joined x.first ++ branch go no x.joined x.second,
   (Term.bin .ge x.final (.int (-4095))).and (x.final.le (.int 0))⟩

theorem statusValid (x : Choice) : Valid (status x) := by
  intro p m ρ all
  simp only [status,List.mem_append,or_imp,forall_and,List.forall_mem_cons,
    Term.imp,Term.holdsImp,Term.holdsOr] at all
  obtain ⟨⟨⟨split,failed,selected,save,bad,go,final,_⟩,first⟩,second⟩ := all
  simp only [status,Term.eq,Term.and,Term.le,Term.holdsEq,Term.holdsAnd,
    Term.holdsGe,Term.holdsLe,Term.valInt,Image.numInt] at failed save bad go final ⊢
  rw [final]
  rcases split with err | ok
  · rw [bad err,failed err]
    simp
  · rw [go ok,save ok]
    rcases selected ok with yes | no
    · exact branchStatus first ok yes
    · exact branchStatus second ok no

def cast (x : Join) (t : Term) : Rule :=
  let positive := x.left.eq .yes
  ⟨[t.range .I64,x.left.eq (.test false (t.le (.int 0))),x.result.eq .no,
    positive.imp (x.yes.eq .yes),positive.imp (x.result.eq x.yes)],t.range .Usize⟩

theorem castValid (x : Join) (t : Term) : Valid (cast x t) := by
  intro p m ρ all
  simp only [cast,List.forall_mem_cons,Term.eq,Term.imp,Term.holdsEq,Term.holdsImp,Term.valTest] at all
  obtain ⟨bound,check,out,made,copy,_⟩ := all
  have positive : 0 < (t.val p ρ).num := by
    apply Int.lt_of_not_ge
    intro low
    have yes : (t.le (.int 0)).holds p ρ := low
    have on : x.left.val p ρ = Term.yes.val p ρ := check.trans (judgedYes.mpr yes)
    rw [copy on,made on] at out
    simp [Term.yes,Term.no] at out
  change (t.range .Usize).holds p ρ
  rw [rangeHolds] at bound ⊢
  simp [Data.inRange,Data.signed,Data.bits] at bound ⊢
  omega

def capacity (x : Credential) (i : Term) (bounded : Bool) : Rule :=
  let length := x.status.le x.buffer.len
  let permitted := if bounded then
    (((Term.int 0).le x.status).and (x.status.le (.int 255))).and length
    else ((Term.int 1).le x.status).and length
  ⟨[.bin .or (error x.status) permitted,x.after.eq x.buffer,
    x.temp.eq x.status,x.result.eq x.temp,i.eq x.result],i.le x.after.len⟩

theorem capacityValid (x : Credential) (i : Term) (bounded : Bool) :
    Valid (capacity x i bounded) := by
  intro p m ρ all
  cases bounded <;>
    simp only [capacity,error,List.forall_mem_cons,Bool.false_eq_true,if_false,if_true,
      Term.and,Term.eq,Term.le,Term.holdsOr,Term.holdsAnd,Term.holdsEq,Term.holdsLe,
      Term.valLen,Term.valInt,Image.numInt] at all ⊢
  all_goals
    obtain ⟨range,buf,temp,result,cast,_⟩ := all
    rw [cast,result,temp,buf]
    omega

def gate (j : Nat) : Join := ⟨flag j,flag (j+1),flag (j+2),flag (j+3),flag (j+4)⟩
def mode : Choice :=
  ⟨flag 50,flag 55,signed 54,⟨signed 62,signed 63,signed 64⟩,
    ⟨signed 74,signed 75,signed 76⟩,signed 77,signed 78,signed 79,signed 80⟩
def read (j n : Nat) : Credential :=
  ⟨signed j,bytes (j+1),.var (.free (j+3) (.Array (.Int .U8) n)),signed (j+4),signed (j+5)⟩

def rules : List Rule :=
  [returned 20,returned 21,
   castTwo (gate 42) (gate 46) (signed 31),lower (size 56),upper (item 27) (size 56),
   castThree (gate 46) (signed 36),lower (size 59),upper (item 32) (size 59),
   castOne (gate 42) (gate 46) (signed 26),lower (size 65),upper (item 22) (size 65),
   castTwo (gate 42) (gate 46) (signed 31),lower (size 68),upper (item 27) (size 68),
   castThree (gate 46) (signed 36),lower (size 71),upper (item 32) (size 71),
   status mode,returned 22,returned 0,returned 23,
   cast (gate 100) (signed 99),lower (size 105),capacity (read 94 255) (size 105) true,
   returned 24,cast (gate 116) (signed 115),lower (size 121),capacity (read 110 4096) (size 121) false,
   returned 25,returned 26,returned 0]

theorem justified {r : Rule} (mem : r ∈ rules) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact returnedValid _ (by decide)
    | exact UpgradeRows.lowerValid _
    | exact UpgradeRows.upperValid _ _
    | exact UpgradeRows.castOneValid _ _ _ rfl
    | exact UpgradeRows.castTwoValid _ _ _ rfl
    | exact UpgradeRows.castThreeValid _ _
    | exact statusValid _
    | exact castValid _ _
    | exact capacityValid _ _ _

#print axioms justified
end Makoto.S1.HostLive.StaticFlow.ServeRows
