import HostScheduleModel

/-! Corresponding table writes at one tick. During the advice
    transition only the selected stack receives a reply. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

def told (t : Table C V) (i : Nat) (y : Raw.Config C) (r : Signal V) :=
  t.resume i 0 ⟨y,some r⟩

def moved (t : Table C V) (i : Nat) (q : Raw.Config C) :=
  t.resume i 0 ⟨q,none⟩

def finished (t : Table C V) (i : Nat) (v : V) :=
  {t with tasks := t.tasks.put i (some (.done 0 (.inr v)))}

def forked (t : Table C V) (i : Nat) (q child : Raw.Config C) :=
  {t with tasks := (moved t i q).tasks.push (.live 0 ⟨child,none⟩)}

theorem engaged (i : Nat) (y : Raw.Config C) (r : Signal V) :
    (told t i y r).tasks.read i = some (.live 0 ⟨y,some r⟩) := by
  simp [told,Tasks.Pool.resume,Tasks.Table.put]

theorem other (same : Matches x t) {i : Nat} (ne : i ≠ x.pool.current.id) (r : Signal V) :
    view ((told t x.pool.current.id y r).tasks.read i) = (x.stack i).map running := by
  simp only [told,Tasks.Pool.resume,Tasks.Table.put,if_neg ne]
  exact same.2 i

theorem movedTable (same : Matches x t) (r : Signal V)
    (still : e.status ≠ .returned) (no : s.next = x.pool.next) :
    Matches ⟨s,stacks cur p x op s e⟩
      (moved (told t x.pool.current.id y r) x.pool.current.id e.state) := by
  refine ⟨same.1.trans no.symm,?_⟩
  intro i
  by_cases hit : i = x.pool.current.id
  · simp [moved,Tasks.Pool.resume,Tasks.Table.put,hit,stacks,still,view,running]
  · simp only [moved,Tasks.Pool.resume,Tasks.Table.put,if_neg hit]
    rw [other same hit]
    cases op <;> simp [stacks,hit,no]

theorem finishedTable (same : Matches x t) (r : Signal V) (v : V)
    (done : e.status = .returned) (no : s.next = x.pool.next) :
    Matches ⟨s,stacks cur p x op s e⟩
      (finished (told t x.pool.current.id y r) x.pool.current.id v) := by
  refine ⟨same.1.trans no.symm,?_⟩
  intro i
  by_cases hit : i = x.pool.current.id
  · simp [finished,Tasks.Table.put,hit,stacks,done,view]
  · simp only [finished,Tasks.Table.put,if_neg hit]
    rw [other same hit]
    cases op <;> simp [stacks,hit,no]

theorem forkedTable (same : Matches x t) (r : Signal V) {fid : Nat} {child : Raw.Config C}
    (fresh : x.pool.current.id < x.pool.next)
    (still : e.status ≠ .returned) (yes : s.next = x.pool.next+1)
    (entry : Raw.beginAt cur p fid = some child) :
    Matches ⟨s,stacks cur p x (.spawn fid) s e⟩
      (forked (told t x.pool.current.id y r) x.pool.current.id e.state child) := by
  have sameNext : (told t x.pool.current.id y r).tasks.next = x.pool.next := same.1
  refine ⟨(congrArg Nat.succ same.1).trans yes.symm,?_⟩
  intro i
  simp only [forked,Tasks.Table.push,Tasks.Table.put,moved,Tasks.Pool.resume,sameNext]
  by_cases born : i = x.pool.next
  · simp [born,stacks,Nat.ne_of_gt fresh,yes,view,running,entry]
  by_cases here : i = x.pool.current.id
  · simp [stacks,here,still,view,running,Nat.ne_of_lt fresh]
  rw [if_neg born,if_neg here,other same here]
  simp [stacks,here,born]

#print axioms engaged
#print axioms other
#print axioms movedTable
#print axioms finishedTable
#print axioms forkedTable
end Makoto.S1.Cooperative.Network.Registry.Simulation
