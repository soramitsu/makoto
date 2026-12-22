import ChainRun

/-! A single heap oracle serves every attempted allocation in execution
order. A refused allocation consumes one answer, just like a success.
Countdown iterations visit i-1 through zero, each in source order. -/
namespace Makoto.S1.Chain

structure Attempt where
  index : Nat
  site : Nat
  call : Call
  deriving DecidableEq

private def sites (k : Nat) : List Call → Nat → List Attempt
  | [],_ => []
  | g::gs,site => ⟨k,site,g⟩ :: sites k gs (site+6)

private def countdown (gs : List Call) (site : Nat) : Nat → List Attempt
  | 0 => []
  | k+1 => sites k gs site ++ countdown gs site k

def Shape.schedule (q : Shape) (i : Nat) : List Attempt :=
  match q.form with
  | .branch l => if i < l then sites i q.calls 2 else []
  | .loop .. => countdown q.calls 5 i
  | .recur .. => countdown q.calls 3 i

def Shape.draws (q : Shape) (i : Nat) : Nat :=
  match q.form with
  | .branch l => if i < l then q.calls.length else 0
  | .loop .. | .recur .. => i * q.calls.length

-- Each form starts below site 6 and advances by 6 per allocator.
-- A taken branch uses k = i, so no countdown round precedes it.
def Shape.grants (q : Shape) (oracle : Heap.Oracle) (cursor i : Nat) : Grants :=
  fun k site => oracle (cursor + (i - (k+1)) * q.calls.length + site / 6)

def runSchedule (oracle : Heap.Oracle) (x : Int) :
    List Attempt → Nat → Roots → Option (Roots × Nat)
  | [],next,a => some (a,next)
  | t::ts,next,a => do
    let (.allocated opt,n) ← Heap.run oracle next (.boxTryNew (Value.num .u8 x)) | none
    runSchedule oracle x ts n (t.call.changed a t.index x opt.isSome)

private theorem sites_length (k : Nat) (gs : List Call) (site : Nat) :
    (sites k gs site).length = gs.length := by
  induction gs generalizing site with
  | nil => rfl
  | cons g gs ih => simp [sites,ih]

private theorem countdown_length (gs : List Call) (site i : Nat) :
    (countdown gs site i).length = i * gs.length := by
  induction i with
  | zero => simp [countdown]
  | succ i ih => simp [countdown,sites_length,ih,Nat.succ_mul,Nat.add_comm]

theorem Shape.schedule_length (q : Shape) (i : Nat) : (q.schedule i).length = q.draws i := by
  unfold Shape.schedule Shape.draws
  cases q.form with
  | branch l => by_cases taken : i < l <;> simp [taken,sites_length]
  | loop | recur => exact countdown_length _ _ _

variable {q : Shape} {cursor i next : Nat}

private theorem sites_run (oracle : Heap.Oracle) (x : Int) (k : Nat) (gs : List Call)
    (site : Nat) (later : List Attempt) (a : Roots)
    (pos : next = cursor + (i - (k+1)) * q.calls.length + site / 6) :
    runSchedule oracle x (sites k gs site ++ later) next a =
      runSchedule oracle x later (next + gs.length) (effect (q.grants oracle cursor i) k x gs site a) := by
  induction gs generalizing a site next with
  | nil => rfl
  | cons g gs ih =>
    have grant : (if oracle next then some (Value.num .u8 x) else none).isSome =
        q.grants oracle cursor i k site := by
      unfold Shape.grants
      rw [← pos]
      cases oracle next <;> rfl
    rw [sites,List.cons_append,runSchedule,effect,List.length_cons]
    change runSchedule oracle x (sites k gs (site+6) ++ later) (next+1)
      (g.changed a k x (if oracle next then some (Value.num .u8 x) else none).isSome) = _
    rw [grant,show next + (gs.length+1) = next+1 + gs.length by omega]
    exact ih _ _ (by omega)

private theorem countdown_run (oracle : Heap.Oracle) (x : Int) (k site : Nat) (a : Roots)
    (low : site < 6) (cap : k ≤ i) (pos : next = cursor + (i-k) * q.calls.length) :
    runSchedule oracle x (countdown q.calls site k) next a =
      some (sweep q.calls (q.grants oracle cursor i) site x k a,cursor + i * q.calls.length) := by
  induction k generalizing next a with
  | zero => simp [countdown,runSchedule,sweep,pos]
  | succ k ih =>
    rw [countdown,sites_run (q := q) (cursor := cursor) (i := i) _ _ _ _ _ _ _ (by omega),sweep]
    apply ih _ (by omega)
    rw [show i-k = i-(k+1)+1 by omega,Nat.succ_mul]
    omega

theorem Shape.schedule_eq (q : Shape) (oracle : Heap.Oracle) (cursor i : Nat) (x : Int) (a : Roots) :
    runSchedule oracle x (q.schedule i) cursor a =
      some (q.output (q.grants oracle cursor i) i x a,cursor + q.draws i) := by
  unfold Shape.schedule Shape.output Shape.draws
  cases q.form with
  | branch l =>
    by_cases taken : i < l
    · have r := sites_run (q := q) (cursor := cursor) (i := i) (next := cursor)
        oracle x i q.calls 2 [] a (by simp)
      simpa only [if_pos taken,List.append_nil,runSchedule] using r
    · simp [taken,runSchedule]
  | loop | recur =>
    exact countdown_run oracle x i _ a (by decide) (Nat.le_refl i) (by simp)

namespace Controls

private def pair (form : Dynamic.Form) : Shape :=
  ⟨2,2,2,form,[⟨0,1,2,2,2,2⟩,⟨2,0,1,2,2,2⟩],2,2,2⟩

private def row (x y : Int) := [Value.num .u8 x,Value.num .u8 y]

private def observe (form : Dynamic.Form) (oracle : Heap.Oracle) :
    Option (List Value × List Value × List Value × Nat) := do
  let a : Roots := fun r => if r = 0 then row 1 2 else if r = 1 then row 3 4 else row 5 6
  let (b,n) ← runSchedule oracle 9 ((pair form).schedule 2) 11 a
  return (b 0,b 1,b 2,n)

-- The middle two approvals land on different sites in different rounds.
private def middle : Heap.Oracle := fun n => n == 12 || n == 13

theorem schedule :
    ((pair (.loop 2 2 1)).schedule 2).map (fun t => (t.index,t.site)) =
      [(1,5),(1,11),(0,5),(0,11)] ∧
    observe (.loop 2 2 1) middle = some (row 3 2,row 3 9,row 9 2,15) ∧
    observe (.recur 2 1) middle = some (row 3 2,row 3 9,row 9 2,15) ∧
    observe (.recur 2 1) (fun _ => false) = some (row 1 2,row 3 4,row 5 6,15) ∧
    observe (.branch 2) (fun _ => true) = some (row 1 2,row 3 4,row 5 6,11) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Makoto.S1.Chain
