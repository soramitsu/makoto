import Tasks
import DataFullOps

/-! Instantiate scheduler arithmetic with the signed and unsigned
    integer operations of the Core evaluator. -/
namespace Makoto.S1.AtomicWords
open Schema Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev V := Raw.Full.Value

def typed (t : IntTy) (v : V) := ∃ n, v = number n t ∧ Raw.Data.inRange t n = true

def add (x y : V) : V :=
  match binary .AddWrap x y with
  | .ok v => v
  | .error _ => empty

theorem arithmetic (t : IntTy) (a b : Int) :
    add (number a t) (number b t) =
      number (wrap (Raw.Data.signed t) (Raw.Data.bits t) (a+b)) t := by
  cases t <;> rfl

theorem closed {t : IntTy} {x y : V} (left : typed t x) (right : typed t y) :
    typed t (add x y) := by
  obtain ⟨a,rfl,_⟩ := left
  obtain ⟨b,rfl,_⟩ := right
  exact ⟨_,arithmetic t a b,(rangeEq _ _).mpr (wrapFits _ _ _)⟩

variable {Q F : Type} {t : IntTy} {s : Spec Q V} {tag cell i j : Nat}
  {m : Tasks.Machine Q V F} {r : Pool Q V} {old : V} {out : State Q V F}

/-- These obligations contain no premise about a particular cell
    reading. They apply even if another task wrote after dispatch. -/
def inputs (t : IntTy) (P : Q → Prop) : Atomic Q V → Prop
  | .load k => ∀ v, typed t v → P (k v)
  | .store x q => typed t x ∧ P q
  | .swap x k | .fetchAddWrap x k => typed t x ∧ ∀ v, typed t v → P (k v)
  | .compareExchange x y k => typed t x ∧ typed t y ∧ ∀ v, typed t v → P (k v)

theorem goals {op : Atomic Q V} (spec : s.cell cell = typed t)
    (ok : inputs t (s.frame tag) op) : op.goals s tag cell add := by
  cases op <;> simp only [Atomic.goals,inputs,spec] at *
  all_goals first | exact ok | exact ⟨ok.1,fun _ x => closed x ok.1,ok.2⟩

def commit (r : Pool Q V) (i tag j cell : Nat) (op : Atomic Q V) (old : V) : Pool Q V :=
  let p := op.commit add old
  (r.resume i tag p.1).replaceCell j (some ⟨.atomic,cell,p.2⟩)

theorem fired {op : Atomic Q V} (machine : m.wrap cell = add)
    (found : r.cells.read j = some ⟨.atomic,cell,old⟩) :
    Fire m r i tag (.atomic j cell op) out ↔
      out = .running (commit r i tag j cell op old) := by
  constructor
  · intro ran
    cases ran with
    | atomic read =>
      rw [found] at read
      cases read
      rw [machine]
      rfl
  · rintro rfl
    unfold commit
    rw [← machine]
    exact .atomic found

theorem preserves {root : Nat} {op : Atomic Q V} {q : Q}
    (machine : m.wrap cell = add) (spec : s.cell cell = typed t)
    (ok : inputs t (s.frame tag) op) (valid : r.Valid s root)
    (live : r.tasks.read i = some (.live tag q))
    (ran : Fire m r i tag (.atomic j cell op) out) : out.valid s root := by
  apply ran.preserves valid live
  change op.goals s tag cell (m.wrap cell)
  rw [machine]
  exact goals spec ok

#print axioms preserves
#print axioms fired
end Makoto.S1.AtomicWords
