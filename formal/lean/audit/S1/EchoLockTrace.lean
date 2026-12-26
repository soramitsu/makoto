import EchoLockCore
import StatsRefinement

/-! Any finite sequence of successful lock operations on a shared cell
    has the same result as applying the decoded callback sequentially
    in dispatch order. Later requests have no snapshot of an old cell. -/
namespace Makoto.S1.EchoLock
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

def layout : StatsRefinement.Layout := ⟨1,.U64⟩

theorem invariant {p : Schema.Program} (decl : StatsRefinement.recognize p 2 = some layout)
    (old : V) : statsValue old = true ↔ StatsRefinement.Valid p 2 old := by
  rw [StatsRefinement.valid_iff decl]
  constructor
  · unfold statsValue
    split <;> try (intro bad; contradiction)
    rename_i r s
    intro ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨r,s,rfl,ok.1.1,ok.1.2,ok.2⟩
  · rintro ⟨r,s,rfl,hr,hs,le⟩
    change (Raw.Data.inRange layout.word r && Raw.Data.inRange layout.word s && decide (s ≤ r)) = true
    simp [hr,hs,le]

/-- Only the scheduler's successful firings appear in this trace. Both
    capture and dispatch must refer to the same original instruction. -/
inductive Trace (m : Machine) (model : Model) (p : Schema.Program) (b : Raw.Budget)
    (fuel : Nat) (stmt : Stmt) (cell : CellId) (start : Pool) : List Request → Pool → Prop
  | empty : Trace m model p b fuel stmt cell start [] start
  | push {qs r after i t a s k q}
      (prior : Trace m model p b fuel stmt cell start qs r)
      (active : r.tasks.read i = some (.live t a))
      (issued : m.dispatch a = request model p b fuel stmt s k)
      (captured : capture p stmt s = some q)
      (same : q.id = cell)
      (fired : Tasks.Fire m r i t (m.dispatch a) (.running after)) :
      Trace m model p b fuel stmt cell start (qs ++ [q]) after

variable {p : Schema.Program} {b : Raw.Budget} {n : Nat} {stmt : Stmt} {cell : CellId}
  {m : Machine} {model : Model} {start after : Pool} {qs : List Request} {old : V}

/-- Check each update using the new input at acquisition time. -/
def replay (p : Schema.Program) (b : Raw.Budget) (n : Nat) (old : V) (qs : List Request) :
    Except Makoto.S1.Fault V :=
  qs.foldlM (fun v q => (run p b n q v).map Prod.fst) old

inductive Updates (p : Schema.Program) (b : Raw.Budget) (n : Nat) (old : V) :
    List Request → V → Prop
  | empty : Updates p b n old [] old
  | push {qs q before next result o}
      (prior : Updates p b n old qs before)
      (evidence : Evidence p b n q before next result o) :
      Updates p b n old (qs ++ [q]) next

theorem serial (trace : Trace m model p b n stmt cell start qs after)
    (found : start.cells.read cell = some ⟨.mutex,2,old⟩) (free : old.owners = []) :
    Tasks.Reachable m (.running start) (.running after) ∧
    (∀ j, j ≠ cell → after.cells.read j = start.cells.read j) ∧
    ∃ v, after.cells.read cell = some ⟨.mutex,2,v⟩ ∧ v.owners = [] ∧
      replay p b n old qs = .ok v ∧ Updates p b n old qs v := by
  induction trace with
  | empty => exact ⟨.refl,fun _ _ => rfl,old,found,free,rfl,.empty⟩
  | @push qs r after i t a s k q prior active issued ok same fired ih =>
    obtain ⟨reachable,unchanged,cur,atCell,noOwners,prev,history⟩ := ih
    have reached := Tasks.Reachable.step reachable (.schedule active fired)
    rw [issued] at fired
    rw [← same] at atCell
    have commitEq := (fire ok atCell).mp fired
    cases ran : run p b n q cur with
    | error => rw [ran] at commitEq; contradiction
    | ok pair =>
      obtain ⟨next,answer⟩ := pair
      rw [ran] at commitEq
      cases commitEq
      obtain ⟨o,e⟩ := evidence (captured ok).1 noOwners ran
      refine ⟨reached,?_,next,?_,e.owners,?_,.push history e⟩
      · intro j ne
        rw [otherCell (by rwa [same])]
        exact unchanged j ne
      · rw [← same]
        exact contents
      · unfold replay at *
        rw [List.foldlM_append,prev]
        simp only [List.foldlM_cons,List.foldlM_nil,bind,Except.bind,ran]
        rfl

/-- In a running trace, validity of the last payload is equivalent to
    evaluating the decoded refinement on the replay result. No assertion
    of validity is built into scheduling. -/
theorem checkedCell (decl : StatsRefinement.recognize p 2 = some layout)
    (trace : Trace m model p b n stmt cell start qs after)
    (found : start.cells.read cell = some ⟨.mutex,2,old⟩)
    (ok : StatsRefinement.Valid p 2 old) :
    (∃ v, after.cells.read cell = some ⟨.mutex,2,v⟩ ∧ StatsRefinement.Valid p 2 v) ↔
    (∃ v, replay p b n old qs = .ok v ∧ statsValue v = true) := by
  obtain ⟨_,_,v,slot,_,ran,_⟩ := serial trace found (statsFree ((invariant decl old).mpr ok))
  constructor
  · rintro ⟨other,here,good⟩
    rw [slot] at here
    cases here
    exact ⟨v,ran,(invariant decl v).mpr good⟩
  · rintro ⟨other,eq,test⟩
    rw [ran] at eq
    cases eq
    exact ⟨v,slot,(invariant decl v).mp test⟩

theorem preserved (decl : StatsRefinement.recognize p 2 = some layout)
    (trace : Trace m model p b n stmt cell start qs after)
    (found : start.cells.read cell = some ⟨.mutex,2,old⟩)
    (ok : StatsRefinement.Valid p 2 old)
    (safe : ∀ q ∈ qs, Preserves p b n q) :
    ∃ v, after.cells.read cell = some ⟨.mutex,2,v⟩ ∧ StatsRefinement.Valid p 2 v := by
  apply (checkedCell decl trace found ok).mpr
  clear trace
  have step (qs : List Request) (good : ∀ q ∈ qs, Preserves p b n q)
      (x : V) (valid : statsValue x = true) :
      ∃ v, replay p b n x qs = .ok v ∧ statsValue v = true := by
    induction qs generalizing x with
    | nil => exact ⟨x,rfl,valid⟩
    | cons q rest ih =>
      obtain ⟨y,z,done,next⟩ := good q (by simp) x valid
      obtain ⟨v,last,result⟩ := ih (fun u mem => good u (.tail q mem)) y next
      refine ⟨v,?_,result⟩
      unfold replay
      rw [List.foldlM_cons,done]
      exact last
  exact step qs safe old ((invariant decl old).mpr ok)

end Makoto.S1.EchoLock
