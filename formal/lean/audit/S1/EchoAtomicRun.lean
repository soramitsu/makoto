import EchoAtomicCore

/-! Interpret the checked calls using the cell present when the
    scheduler fires the action. The continuation receives both the
    destination local and the old word. -/
namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev V := Raw.Full.Value
abbrev K (Q : Type) := Nat → V → Q
def word (x : Int) := number x .U64
def update (a : Site) (x : Int) : Int :=
  if increments a then wrap false 64 (x+1) else x

variable {Q F : Type} {i tag j cell : Nat} {m : Tasks.Machine Q V F} {r : Pool Q V}
  {a : Site} {k : K Q} {x : Int} {out : State Q V F} {stmt : Stmt} {s : Slots}

def op (a : Site) (k : K Q) : Atomic Q V :=
  if increments a then .fetchAddWrap (word 1) (k (dst a)) else .load (k (dst a))

def request (s : Slots) (cell : Nat) (stmt : Stmt) (k : K Q) : Option (Action Q V F) := do
  let (a,j) ← resolve s cell stmt
  return .atomic j cell (op a k)

def after (r : Pool Q V) (i tag j cell : Nat) (a : Site) (k : K Q) (x : Int) :=
  (r.resume i tag (k (dst a) (word x))).replaceCell j (some ⟨.atomic,cell,word (update a x)⟩)

theorem transition (machine : m.wrap cell = AtomicWords.add)
    (found : r.cells.read j = some ⟨.atomic,cell,word x⟩) :
    Fire m r i tag (.atomic j cell (op a k)) out ↔
      out = .running (after r i tag j cell a k x) := by
  rw [AtomicWords.fired machine found]
  cases a <;> rfl

theorem issued (machine : m.wrap cell = AtomicWords.add)
    (found : r.cells.read j = some ⟨.atomic,cell,word x⟩)
    (read : resolve s cell stmt = some (a,j)) :
    (∃ action, request s cell stmt k = some action ∧ Fire m r i tag action out) ↔
      out = .running (after r i tag j cell a k x) := by
  simp only [request,read,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,rfl,ran⟩
    exact (transition machine found).mp ran
  · exact fun h => ⟨_,rfl,(transition machine found).mpr h⟩

theorem contents :
    (after r i tag j cell a k x).cells.read j = some ⟨.atomic,cell,word (update a x)⟩ := by
  simp [after,Pool.replaceCell,Table.put]

theorem other {l : Nat} (ne : l ≠ j) :
    (after r i tag j cell a k x).cells.read l = r.cells.read l := by
  simp [after,Pool.replaceCell,Pool.resume,Table.put,ne]

theorem continued :
    (after r i tag j cell a k x).tasks.read i = some (.live tag (k (dst a) (word x))) := by
  simp [after,Pool.replaceCell,Pool.resume,Table.put]

theorem eligible {spec : Spec Q V}
    (full : spec.cell cell = AtomicWords.typed .U64)
    (resume : ∀ v, AtomicWords.typed .U64 v → spec.frame tag (k (dst a) v)) :
    (op a k).goals spec tag cell AtomicWords.add := by
  apply AtomicWords.goals full
  cases a with
  | poll => exact resume
  | service | failed => exact ⟨⟨1,rfl,by decide⟩,resume⟩

theorem program {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoShared.safe p = true ∧ locations p = some f ∧
      ∀ (a : Site) (mu : Handle) (j cell : Nat), 0 < j →
        ∀ (Q F : Type) (m : Tasks.Machine Q V F) (r : Pool Q V) (i tag : Nat)
          (k : K Q) (x : Int) (out : State Q V F), m.wrap cell = AtomicWords.add →
          r.cells.read j = some ⟨.atomic,cell,word x⟩ →
          ((∃ action, request (refs a mu (counter j cell)) cell (f a) k = some action ∧
            Fire m r i tag action out) ↔ out = .running (after r i tag j cell a k x)) := by
  obtain ⟨p,f,unique,good,loc,all⟩ := decoded ok
  exact ⟨p,f,unique,good,loc,fun a mu _ cell pos _ _ _ _ _ _ _ _ _ machine found =>
    issued machine found (identified (all a) mu cell pos)⟩

#print axioms program
#print axioms eligible
end Makoto.S1.EchoCounter
