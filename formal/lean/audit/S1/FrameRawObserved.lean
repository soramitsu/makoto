import FrameRawLimit

/-! A finite list of observed calls with their returned verdicts and exact
    interpreter counters. The call relation is defined solely by the rows.
    A proof of the checked executions separately implies coverage. -/

namespace NativeProof.Frames.Observed
open RuntimeTrace RuntimeEntry TypeErasure RuntimeRefinement HostMatrixSource
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

structure Observation where
  cells : List Nat
  weights : List Nat
  columns : Nat
  ticks : Nat
  answer : Bool

def calls (records : List Observation) : Calls := fun c w n out =>
  ∃ r ∈ records, c = r.cells ∧ w = r.weights ∧ n = r.columns ∧
    out = .ok (.returned (.bool r.answer))

def Matches (p : Program) (f : TypedFn) (r : Observation) : Prop :=
  ∃ fuel, Raw.verdict p fuel (Storage.start f (params r.cells r.weights r.columns)) =
    some (r.ticks,r.answer)

variable {records : List Observation} {p : Program} {f : TypedFn}
    {rows : List (List Coeff)} {ws : List Weight}

theorem longer {x : Storage.Machine} {fuel : Nat} {answer : Nat × Bool}
    (hit : Raw.verdict p fuel x = some answer) (extra : Nat) :
    Raw.verdict p (fuel+extra) x = some answer := by
  induction fuel generalizing x with
  | zero =>
    cases x with
    | active => cases hit
    | returned n v out =>
      cases v with
      | flag => cases extra <;> exact hit
      | _ => cases hit
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases x with
    | returned n v out => cases v <;> exact hit
    | active n frames =>
      simp only [Raw.verdict,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
      obtain ⟨y,moved,done⟩ := hit
      exact ⟨y,moved,ih done⟩

theorem unique {x : Storage.Machine} {a b : Nat} {r q : Nat × Bool}
    (first : Raw.verdict p a x = some r) (second : Raw.verdict p b x = some q) : r = q := by
  have later := longer second a
  rw [Nat.add_comm] at later
  exact Option.some.inj ((longer first b).symm.trans later)

theorem histories (checked : ∀ r ∈ records, Matches p f r) :
    Raw.covered p f (calls records) := by
  intro c w n yes
  obtain ⟨r,mem,rfl,rfl,rfl,out⟩ := yes.2
  have verdict : r.answer = true := by
    simpa using out.symm
  obtain ⟨fuel,run⟩ := checked r mem
  rw [verdict] at run
  exact ⟨_,rfl,Raw.completed run⟩

theorem reported {r : Observation} (mem : r ∈ records)
    (sent : build rows ws = .invoke r.cells r.weights r.columns) :
    Host (calls records) rows ws (.ok r.answer) := by
  rw [Host,sent]
  exact ⟨_,⟨r,mem,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- Every row with zero weight is ignored during transport, including
    rows before or after the observed nonzero witness. -/
def padded (before after : List Coeff) : List (List Coeff) :=
  (before ++ [-1] ++ after).map fun z => [z]

def selection (before after : List Coeff) : List Weight :=
  List.replicate before.length 0 ++ [1] ++ List.replicate after.length 0

private theorem silent (zs : List Coeff) (cs weights : List Nat) :
    emit ((zs.map fun z => [z]).zip (List.replicate zs.length 0)) cs weights = (cs,weights) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons,List.zip_cons_cons]
    exact ih

private theorem transport (before after : List Coeff) :
    emit ((padded before after).zip (selection before after)) [] [] = ([1,1,0],[1]) := by
  induction before with
  | nil =>
    simp only [padded,selection,List.nil_append,List.length_nil,List.replicate_zero,
      List.cons_append,List.map_cons,List.zip_cons_cons]
    exact silent after [1,1,0] [1]
  | cons x xs ih =>
    simp only [padded,selection,List.length_cons,List.replicate_succ,
      List.cons_append,List.map_cons,List.zip_cons_cons]
    exact ih

theorem sent (before after : List Coeff) (size : before.length + 1 + after.length ≤ 65536) :
    build (padded before after) (selection before after) = .invoke [1,1,0] [1] 1 := by
  have nonempty : padded before after ≠ [] := by simp [padded]
  have widths : ∀ r ∈ padded before after, r.length = 1 := by
    intro r mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have limit : (padded before after).length ≤ 65536 := by simp [padded]; omega
  have aligned : (padded before after).length = (selection before after).length := by
    simp [padded,selection]
  have input := transport before after
  cases h : padded before after with
  | nil => contradiction
  | cons hd tail =>
    rw [h] at widths limit aligned input
    have width := widths hd (by simp)
    have uniform : ((hd::tail).any fun row => row.length != 1) = false := by
      simpa using widths
    simp only [build,width,aligned,uniform,input]
    rw [aligned] at limit
    simp [limit]

/-- Fixed inputs and results of the twelve Rust comparison calls. The
    replay launcher also checks every field against a fresh execution. -/
def negative : Observation := ⟨[1,1,0],[1],1,95,true⟩

def cancellation : Observation := ⟨[1,1,0,0,1,0,0,0,0,1,1,0],[1,1],2,247,true⟩

def trials : List Observation :=
  [⟨[],[],1,6,false⟩, negative, ⟨[0,1,0],[1],1,87,false⟩,
   ⟨[1,1,1],[1],1,260,true⟩, ⟨[0,1,1],[1],1,255,false⟩,
   ⟨[1,1,0],[65536],1,306,true⟩, ⟨[2,1,0],[1],1,53,false⟩,
   ⟨[1,1],[1],1,23,false⟩, ⟨[1,1,0],[1],0,11,false⟩, ⟨[1,1,0],[0],1,54,false⟩,
   cancellation, ⟨[1,1,0,0,1,0,0,0,0,0,0,0],[1,1],2,242,false⟩]

theorem unlisted : ¬ Host (calls trials) [[-2]] [1] (.ok true) := by
  have input : build [[-2]] [1] = .invoke [1,2,0] [1] 1 := by decide +kernel
  rw [Host,input]
  simp [calls,trials,negative,cancellation]

theorem reversed : ¬ Host (calls trials) [[1]] [1] (.ok true) := by
  have input : build [[1]] [1] = .invoke [0,1,0] [1] 1 := by decide +kernel
  rw [Host,input]
  simp [calls,trials,negative,cancellation,Except.bind,RuntimeRefinement.verdict]

end NativeProof.Frames.Observed
