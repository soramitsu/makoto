import HostProjectedGoalTerms

/-! Universal clauses are rechecked in the scope of every binder.
    Equality uses the typed normalization of both source expressions. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

variable {term x y : Spec} {u : Goal.View} {paths : List Path}

def equal (f : Func) (j fuel : Nat) (x y : Spec) : Bool :=
  (normalize f j fuel false x).any fun l =>
    (normalize f j fuel false y).any fun r => decide (l = r)

def check (f : Func) (j : Nat) : Nat → Spec → Bool
  | 0,_ => false
  | n+1,b =>
    match b.kind with
    | .Binary .Eq x y => equal f j n x y
    | .Binary .And x y => check f j n x && check f j n y
    | .Forall _ a => check f j n a
    | _ => false

def accepts (f : Func) (n : Nat) (paths : List Path) : Bool :=
  (questions f paths).all fun row => check f row.path.parameter n row.clause.prop

variable [Goal.Meaning]

theorem identical (rel : Related f j u) (ok : equal f j n x y = true) :
    Goal.mean p u x = Goal.mean p u y := by
  simp only [equal,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨l,left,_,right,rfl⟩ := ok
  exact (agrees (p := p) rel left).trans (agrees rel right).symm

theorem bound (rel : Related f j u) (bs : List Binder)
    (valid : ∀ z, Related f j z → (Goal.mean p z term).yes) :
    Goal.spread p bs u (fun z => (Goal.mean p z term).yes) := by
  induction bs generalizing u with
  | nil => exact valid u rel
  | cons h bs ih =>
    obtain ⟨i,name,ty,range⟩ := h
    cases range with
    | none => rw [Goal.spread]; intro val typed; exact ih rel
    | some pair =>
      obtain ⟨lo,hi⟩ := pair
      rw [Goal.spread]
      intro val lower upper
      exact ih rel

theorem holds (ok : check f j n term = true) (rel : Related f j u) :
    (Goal.mean p u term).yes := by
  induction n generalizing term u with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨kind,ty,sp⟩ := term
    rw [check] at ok
    simp only at ok
    split at ok <;> try contradiction
    · simp only [Goal.mean,Goal.meanBinary,Goal.judgedYes,identical (p := p) rel ok]
      split <;> simp
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Goal.mean,Goal.meanBinary,Goal.judgedYes]
      exact ⟨ih left rel,ih right rel⟩
    · simp only [Goal.mean,Goal.judgedYes]
      exact bound rel _ (fun _ h => ih ok h)

theorem valid (ok : accepts f n paths = true) : AllGoals p f paths := by
  intro q mem v rel
  exact holds (List.all_eq_true.mp ok q mem) rel

#print axioms identical
#print axioms bound
#print axioms holds
#print axioms valid
end Makoto.S1.HostReserve.Projected.Post
