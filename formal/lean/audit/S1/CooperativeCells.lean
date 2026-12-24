import Tasks

/-! Payload projection of makoto-interp's cell map. The outer option
    distinguishes absence from a live but locked cell. -/
namespace Makoto.S1.Cooperative.Cells
open Makoto.S1.Tasks
set_option autoImplicit false

abbrev Store (V : Type) := Nat → Option (Option V)
variable {Q V F : Type}

def write (h : Store V) (i : Nat) (x : Option (Option V)) : Store V :=
  fun j => if j = i then x else h j

def take (h : Store V) (i : Nat) : Option (V × Store V) := do
  let some (some v) := h i | none
  return (v,write h i none)

def lock (h : Store V) (i : Nat) : Option (V × Store V) := do
  let some (some v) := h i | none
  return (v,write h i (some none))

def unlock (h : Store V) (i : Nat) (v : V) : Option (Store V) :=
  match h i with
  | some none => some (write h i (some (some v)))
  | _ => none

theorem once (h : Store V) (i : Nat) (x : V) (rest : Store V)
    (ok : take h i = some (x,rest)) :
    h i = some (some x) ∧ take rest i = none ∧
    (∀ j, j ≠ i → rest j = h j) := by
  unfold take at ok
  split at ok <;> try contradiction
  cases ok
  simp [*,take,write]
  exact fun _ h a => False.elim (h a)

theorem exclusive (h : Store V) (i : Nat) (x : V) (old : h i = some (some x))
    (next : V) :
    ∃ held after, lock h i = some (x,held) ∧ lock held i = none ∧ take held i = none ∧
      unlock held i next = some after ∧ unlock after i next = none ∧
      after = write h i (some (some next)) := by
  refine ⟨write h i (some none),write (write h i (some none)) i (some (some next)),?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [lock,unlock,take,old,write]
  funext j
  by_cases e : j = i <;> simp [write,e]

def project (r : Pool Q V) : Store V :=
  fun i => (r.cells.read i).map (fun c => some c.value)

theorem install (p : Pool Q V) (i tag j : Nat) (q : Q) (c : Cell V) :
    project ((p.resume i tag q).replaceCell j (some c)) =
      write (project p) j (some (some c.value)) := by
  funext k
  simp only [project,Pool.resume,Pool.replaceCell,Table.put,write]
  split <;> rfl

variable [DecidableEq V]

def atomic (wrap : V → V → V) (h : Store V) (i : Nat) (op : Atomic Q V) :
    Option (Q × Store V) := do
  let some (some old) := h i | none
  match op with
  | .load k => return (k old,h)
  | .store x q => return (q,write h i (some (some x)))
  | .swap x k => return (k old,write h i (some (some x)))
  | .compareExchange expected x k =>
      if old = expected then return (k old,write h i (some (some x)))
      else return (k old,h)
  | .fetchAddWrap delta k => return (k old,write h i (some (some (wrap old delta))))

/-- Observe an unsuccessful CAS or a load as a physically unchanged store,
    despite the abstract transition replacing the cell record. -/
theorem commits (wrap : V → V → V) (h : Store V) (i : Nat) (op : Atomic Q V)
    (x : V) (prior : h i = some (some x)) :
    let out := op.commit wrap x
    atomic wrap h i op = some (out.1,write h i (some (some out.2))) := by
  have idempotent : write h i (some (some x)) = h := by
    funext j
    by_cases c : j = i <;> simp [write,c,prior]
  cases op <;> simp [atomic,prior,Atomic.commit,idempotent]
  split <;> simp_all

theorem atomicStep (m : Machine Q V F) (r : Pool Q V) (i tag j t : Nat)
    (op : Atomic Q V) (x : V) (found : r.cells.read j = some ⟨.atomic,t,x⟩) :
    ∃ q p, atomic (m.wrap t) (project r) j op = some (q,project p) ∧
      Fire m r i tag (.atomic j t op) (.running p) ∧
      (∀ k, k ≠ j → project p k = project r k) := by
  let v := op.commit (m.wrap t) x
  refine ⟨v.1,(r.resume i tag v.1).replaceCell j (some ⟨.atomic,t,v.2⟩),?_,.atomic found,?_⟩
  · rw [install]
    exact commits _ _ _ _ x (by simp [project,found])
  · intro k different
    rw [install,write,if_neg different]

theorem criticalSection (m : Machine Q V F) (r : Pool Q V) (i tag j t : Nat)
    (call : Lock Q V F) (old next answer : V) (o : Oracle)
    (found : r.cells.read j = some ⟨.mutex,t,old⟩)
    (ran : call.body old o (.ok (next,answer))) :
    ∃ held p, lock (project r) j = some (old,held) ∧ lock held j = none ∧
      unlock held j next = some (project p) ∧
      Fire m r i tag (.withLock j t call) (.running p) := by
  obtain ⟨held,after,taken,busy,_,released,_,e⟩ :=
    exclusive (project r) j old (by simp [project,found]) next
  refine ⟨held,(r.resume i tag (call.resume answer)).replaceCell j (some ⟨.mutex,t,next⟩),
    taken,busy,?_,.withLock found ran⟩
  rw [install,released,e]

theorem consuming (m : Machine Q V F) (r : Pool Q V) (i tag j t : Nat)
    (kind : Kind) (x : V) (k : V → Q) (found : r.cells.read j = some ⟨kind,t,x⟩) :
    ∃ p, take (project r) j = some (x,project p) ∧ take (project p) j = none ∧
      Fire m r i tag (.intoInner j kind t k) (.running p) := by
  let p := (r.resume i tag (k x)).replaceCell j none
  have eq : project p = write (project r) j none := by
    funext n
    simp only [p,Pool.resume,project,Pool.replaceCell,Table.put,write]
    split <;> rfl
  exact ⟨p,by simp [eq,take,project,found],by simp [eq,take,write],.intoInner found⟩

theorem addWrap {w : Nat} (x y : BitVec w) :
    (x + y).toNat = (x.toNat + y.toNat) % 2^w := BitVec.toNat_add _ _

#print axioms once
#print axioms exclusive
#print axioms install
#print axioms commits
#print axioms atomicStep
#print axioms criticalSection
#print axioms consuming
#print axioms addWrap
end Makoto.S1.Cooperative.Cells

