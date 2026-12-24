import TaskProgress

/-!
No cycle of pending joins is reachable, even among detached workers.
The proof uses a rank constructed by each successful fork. Independently of
the counting argument for pool progress, it follows the actual dependencies
of any chosen live task and identifies an enabled task at the end.
-/

namespace Makoto.S1.Tasks.Rights

variable {Q V F : Type} {R : RightsOf Q} {r : Pool Q V} {entry : Q} {root : Tag}
  {s : Spec Q V} {m : Machine Q V F} {i j : TaskId}

/-- A join waiting specifically for the worker named in its dispatch. -/
def Waits (m : Machine Q V F) (r : Pool Q V) (i j : TaskId) :=
  ∃ t q u k child, r.tasks.read i = some (.live t q) ∧
    m.dispatch q = .join j u k ∧ r.tasks.read j = some (.live u child)

inductive Chain (m : Machine Q V F) (r : Pool Q V) : TaskId → TaskId → Prop
  | one {i j : TaskId} : Waits m r i j → Chain m r i j
  | more {i j k : TaskId} : Waits m r i j → Chain m r j k → Chain m r i k

private theorem upper (f : Nat → Nat) (n : Nat) : ∃ bound, ∀ i, i < n → f i < bound := by
  induction n with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨bound,smaller⟩ := ih
    refine ⟨bound + f n + 1,?_⟩
    intro i lt
    by_cases same : i = n
    · subst i
      omega
    · have := smaller i (by omega)
      omega

variable [DecidableEq V]

theorem Waits.higher (policy : Policy R m s) (valid : r.Valid s root)
    {rank : TaskId → Nat} (order : Ranked R r rank)
    (wait : Waits m r i j) : rank i < rank j := by
  obtain ⟨t,q,u,k,_,active,act,_⟩ := wait
  have rule := policy t q (valid.tasks.2 _ _ active).2.2
  rw [act] at rule
  exact order i j u ⟨_,_,active,rule.1⟩

theorem Chain.higher (policy : Policy R m s) (valid : r.Valid s root)
    {rank : TaskId → Nat} (order : Ranked R r rank)
    (chain : Chain m r i j) : rank i < rank j := by
  induction chain with
  | one wait => exact wait.higher policy valid order
  | more wait _ higher => exact Nat.lt_trans (wait.higher policy valid order) higher

theorem acyclic (goals : AllGoals m s) (policy : Policy R m s)
    (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r)) :
    ¬Chain m r i i := by
  have g : Good R r := preserve goals policy init empty run
  obtain ⟨_,order⟩ := g.order
  exact fun h => Nat.lt_irrefl _ (h.higher policy (sound goals init _ run) order)

def Enabled (m : Machine Q V F) (r : Pool Q V) (i : TaskId) :=
  ∃ t q out, r.tasks.read i = some (.live t q) ∧ Fire m r i t (m.dispatch q) out

theorem ready_or_waits (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (valid : r.Valid s root) (g : Good R r)
    (live : Live r i) :
    Enabled m r i ∨ ∃ j, Waits m r i j := by
  obtain ⟨t,q,active⟩ := live
  have frame := (valid.tasks.2 _ _ active).2.2
  have handles := g.handles active (policy t q frame)
  have replies := responsive t q frame
  by_cases wait : (m.dispatch q).Waiting r
  · cases act : m.dispatch q with
    | host =>
      rw [act] at replies wait
      exact False.elim (wait replies)
    | join =>
      rw [act] at wait
      obtain ⟨child,present⟩ := wait
      exact .inr ⟨_,t,q,_,_,child,active,act,present⟩
    | _ => rw [act] at wait; exact False.elim wait
  have defined : (m.dispatch q).Defined r := by
    have ok := goals t q frame
    cases act : m.dispatch q with
    | withLock j u call =>
      rw [act] at ok handles
      obtain ⟨old,read⟩ := handles
      have inv := (valid.cells.2 _ _ read).2
      obtain ⟨_,_,ran⟩ := ok.progress _ inv (ok.pre _ inv) (fun _ => false)
      exact ⟨_,_,_,read,ran⟩
    | _ => trivial
  obtain ⟨out,fire⟩ := (fire_iff (m := m) (i := i) (tag := t)).mpr ⟨handles,wait,defined⟩
  exact .inl ⟨t,q,out,active,fire⟩

theorem dependency (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r)) (live : Live r i) :
    Enabled m r i ∨ ∃ j, Chain m r i j ∧ Enabled m r j := by
  have g : Good R r := preserve goals policy init empty run
  have valid := sound goals init _ run
  obtain ⟨rank,order⟩ := g.order
  obtain ⟨bound,lt⟩ := upper rank r.tasks.next
  induction i using (measure fun k => bound - rank k).wf.induction with
  | h i ih =>
    rcases ready_or_waits goals policy responsive valid g live with ok | ⟨j,w⟩
    · exact .inl ok
    have higher := w.higher policy valid order
    have child : Live r j := by
      obtain ⟨_,_,_,_,_,_,_,read⟩ := w
      exact ⟨_,_,read⟩
    have smaller : bound - rank j < bound - rank i := by
      obtain ⟨_,_,read⟩ := child
      have := lt _ (valid.tasks.2 _ _ read).1.2
      omega
    rcases ih j smaller child with ready | ⟨k,chain,ready⟩
    · exact .inr ⟨j,.one w,ready⟩
    · exact .inr ⟨k,.more w chain,ready⟩

end Makoto.S1.Tasks.Rights
