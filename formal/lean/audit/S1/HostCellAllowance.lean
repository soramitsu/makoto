import HostCellFuel
import HostCellReturn

/-! Count the parent transitions after spawn, preserving the original
    step cutoff. Only the suffix beginning at the suspended cursor gets
    two more ticks. The child has an independent clock and is not run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def toLimit (j : Post.Task) : Tape := (Post.before j).map (Post.advice j)
def suffix (j : Post.Task) : Tape := (Post.later j).map (Post.advice j)

def untilCost (j : Post.Task) := if j.isSome then 3 else 2
def extraCost (j : Post.Task) := if j.isSome then 5 else 3
def postCost (j : Post.Task) := if j.isSome then 8 else 5
def atCost (j : Post.Task) := if j.isSome then 77 else 76
def fullCost (j : Post.Task) := if j.isSome then 82 else 79

/-- The suffix always starts at the exhausted cursor. Charge one
    unit per dispatch, even for actions that add no source tick. -/
def continueAt (p : Schema.Program) (b : Raw.Budget) : Nat → Ctrl → Tape → Option Ctrl
  | _,c,[] => some c
  | 0,_,_::_ => none
  | n+1,c,a::xs => do
    let e := Raw.step Raw.machine p b a c
    guard (e.status == .running)
    continueAt p b n e.state xs

/-- Meter just the two post-spawn parts, without rerunning setup. -/
def post (p : Schema.Program) (j : Post.Task) (fuel : Nat) (c : Ctrl) : Option Ctrl := do
  let atLimit ← replay p fuel c (toLimit j)
  continueAt p Post.longer (fuel - (toLimit j).length) atLimit (suffix j)

/-- Charge the ordinary prefix and both selected parent segments to
    the same allowance. Do not reset it at either boundary. -/
def capped (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (header : Start)
    (j : Post.Task) (fuel : Nat) : Option Ctrl := do
  let (c,xs) ← tape p o s header
  replay p fuel c (xs ++ toLimit j)

def resumed (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (header : Start)
    (j : Post.Task) (fuel : Nat) : Option Ctrl := do
  let (c,xs) ← tape p o s header
  let first := xs ++ toLimit j
  let atLimit ← replay p fuel c first
  continueAt p Post.longer (fuel - first.length) atLimit (suffix j)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
  {header launch z child : Start} {j : Post.Task} {c stop final : Ctrl}
  {b : Raw.Budget} {ops : List Nat}

theorem toPath (h : Post.Trace p root.budget j ops c stop) :
    Path p c (ops.map (Post.advice j)) stop := by
  induction h with
  | done => exact .done _
  | step _ _ ran _ ih => exact .more ran ih

theorem continuation (h : Post.Trace p b j ops c final) (fuel : Nat) :
    continueAt p b fuel c (ops.map (Post.advice j)) =
      (if ops.length ≤ fuel then some final else none) ∧
    Raw.run Raw.machine p b c (ops.map (Post.advice j)) = (.running,final) := by
  induction h generalizing fuel with
  | done => simp [continueAt,Raw.run]
  | step _ _ ran _ ih =>
    constructor
    · cases fuel with
      | zero => simp [continueAt]
      | succ n => simp [continueAt,ran,guard,(ih n).1]
    · simpa only [List.map_cons,Raw.run,ran,Raw.continuing,if_true] using (ih fuel).2

private theorem first {j : Post.Task} :
    ∃ xs, suffix j = Post.advice j (Post.nextSite j) :: xs := by
  cases j <;> exact ⟨_,rfl⟩

theorem original (h : Post.Path p j c stop final) (fuel : Nat) :
    continueAt p root.budget fuel stop (suffix j) = none ∧
    (Raw.run Raw.machine p root.budget stop (suffix j)).1 = .abort .steps := by
  obtain ⟨_,eq⟩ := first (j := j)
  rw [eq]
  cases fuel <;> simp [continueAt,Raw.run,h.rejected,Raw.continuing,guard]

structure Allowance (p : Schema.Program) (o : Heap.Oracle) (s : Chain)
    (header z : Start) (j : Post.Task) (stop final : Ctrl) : Prop where
  path : Post.Path p j z.ctrl stop final
  atSpawn : z.ctrl.ticks = 62
  before : ∀ fuel, replay p fuel z.ctrl (toLimit j) =
      if untilCost j ≤ fuel then some stop else none
  after : ∀ fuel, continueAt p Post.longer fuel stop (suffix j) =
      if extraCost j ≤ fuel then some final else none
  both : ∀ fuel, post p j fuel z.ctrl =
      if postCost j ≤ fuel then some final else none
  atLimit : ∀ fuel, capped p o s header j fuel =
      if atCost j ≤ fuel then some stop else none
  extended : ∀ fuel, resumed p o s header j fuel =
      if fullCost j ≤ fuel then some final else none
  blocked : ∀ fuel, continueAt p root.budget fuel stop (suffix j) = none
  actual : ∃ c xs, Raw.beginAt Raw.machine p 10 = some c ∧ tape p o s header = some (c,xs) ∧
      (xs ++ toLimit j).length = atCost j ∧ (xs ++ toLimit j ++ suffix j).length = fullCost j ∧
      Raw.run Raw.machine p root.budget c (xs ++ toLimit j) = (.running,stop) ∧
      (Raw.run Raw.machine p root.budget c (xs ++ toLimit j ++ suffix j)).1 = .abort .steps ∧
      Raw.run Raw.machine p Post.longer stop (suffix j) = (.running,final)

theorem allowance (a : Exact p o s header z) (h : Post.Path p j z.ctrl stop final) :
    Allowance p o s header z j stop final := by
  obtain ⟨c,xs,entered,available,count,raw,_⟩ := a.trace
  have firstRun : Path p z.ctrl (toLimit j) stop := toPath h.first
  have combined := raw.append firstRun
  have early : (toLimit j).length = untilCost j := by cases j <;> rfl
  have extra : (Post.later j).length = extraCost j := by cases j <;> rfl
  have limited : (xs ++ toLimit j).length = atCost j := by
    rw [List.length_append,count,early]
    cases j <;> rfl
  have total : (xs ++ toLimit j ++ suffix j).length = fullCost j := by
    rw [List.length_append,limited,suffix,List.length_map,extra]
    cases j <;> rfl
  have after (n : Nat) : continueAt p Post.longer n stop (suffix j) =
      if extraCost j ≤ n then some final else none := by
    simpa only [suffix,extra] using (continuation h.extended n).1
  refine ⟨h,a.ticks,fun n => ?_,after,fun n => ?_,fun n => ?_,fun n => ?_,fun n => (original h n).1,
    c,xs,entered,available,limited,total,combined.actual,?_,(continuation h.extended 0).2⟩
  · rw [firstRun.charged,early]
  · simp only [post,Option.bind_eq_bind,firstRun.charged n,early]
    have add : postCost j = untilCost j + extraCost j := by cases j <;> rfl
    split
    · simp only [Option.bind_some,after]; split <;> split <;> first | rfl | omega
    · rw [if_neg (by omega : ¬ postCost j ≤ n)]; rfl
  · simp [capped,available,combined.charged n,limited]
  · simp only [resumed,available,Option.bind_eq_bind,Option.bind_some,combined.charged n,limited]
    have add : fullCost j = atCost j + extraCost j := by cases j <;> rfl
    split
    · simp only [Option.bind_some,after]; split <;> split <;> first | rfl | omega
    · rw [if_neg (by omega : ¬ fullCost j ≤ n)]; rfl
  · rw [Raw.splice,combined.actual]
    exact (original h 0).2

theorem scheduledAllowance (h : Scheduled p o s header launch z child) (ok : counted p = true)
    (yes : Bool) (checked : Post.validate p z (Post.selected yes) = some (stop,final)) :
    let j := Post.selected yes
    let r := resultPool (incoming s o launch) z child yes
    Post.FromSpawn p o s r z j stop final ∧ Allowance p o s header z j stop final := by
  have post := (Post.fromSpawn h yes checked).1
  exact ⟨post,allowance (exactFuel h ok) post.path⟩

#print axioms original
#print axioms allowance
#print axioms scheduledAllowance
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
