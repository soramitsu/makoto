import EchoAtomicRun

/-! Count both kinds of completions across interleaved task steps.
    A step outside the three sites is permitted when its actual
    action cannot overwrite, take or allocate this counter. -/
namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {Q F : Type} {m : Tasks.Machine Q V F} {r u v : Pool Q V}
  {i tag j cell : Nat} {action : Action Q V F} {f : Site → Stmt}
  {xs : List Site}

def separate (j next : Nat) : Action Q V F → Prop
  | .newCell .. => j ≠ next
  | .intoInner l .. | .withLock l .. | .atomic l .. => j ≠ l
  | _ => True

theorem framed (diff : separate j r.cells.next action)
    (ran : Fire m r i tag action (.running u)) : u.cells.read j = r.cells.read j := by
  cases ran <;> first | rfl | simp [separate] at diff <;>
    simp [Pool.resume,Pool.replaceCell,Table.put,Table.push,diff]

/-- The site list is in reverse chronological order. Intermediate
    steps must be dispatched by live tasks in the actual pool. -/
inductive Trace (m : Tasks.Machine Q V F) (r : Pool Q V) (j cell : Nat) (f : Site → Stmt) :
    List Site → Pool Q V → Prop where
  | start : Trace m r j cell f [] r
  | other {xs u v i tag q} :
      Trace m r j cell f xs u → u.tasks.read i = some (.live tag q) →
      separate j u.cells.next (m.dispatch q) →
      Fire m u i tag (m.dispatch q) (.running v) → Trace m r j cell f xs v
  | visit {xs u v i tag q} (a : Site) (mu : Handle) (k : K Q) :
      Trace m r j cell f xs u → u.tasks.read i = some (.live tag q) →
      request (refs a mu (counter j cell)) cell (f a) k = some (m.dispatch q) →
      Fire m u i tag (m.dispatch q) (.running v) → Trace m r j cell f (a::xs) v

def count (xs : List Site) := (xs.filter increments).length
def total (xs : List Site) := wrap false 64 (count xs : Int)

theorem next (a : Site) (xs : List Site) : update a (total xs) = total (a::xs) := by
  by_cases add : increments a = true
  · simp only [update,add,ite_true,total,count,List.filter_cons,List.length_cons,Int.natCast_succ]
    apply wrapCong
    rw [show ∀ x y : Int, x+1-(y+1) = x-y from by intros; omega]
    exact wrapResidue ..
  · simp [update,add,total,count]

theorem measured (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩) (trace : Trace m r j cell f xs u) :
    Reachable m (.running r) (.running u) ∧
      u.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ := by
  induction trace with
  | start => exact ⟨.refl,zero⟩
  | other _ live diff fire ih =>
    exact ⟨.step ih.1 (.schedule live fire),(framed diff fire).trans ih.2⟩
  | visit a mu k _ live called fire ih =>
    refine ⟨.step ih.1 (.schedule live fire),?_⟩
    have whereAt := identified (read a) mu cell pos
    have done := (issued (k := k) machine ih.2 whereAt).mp ⟨_,called,fire⟩
    cases done
    rw [← next]
    exact contents

theorem atPoll {k : K Q} {mu : Handle} {q : Q}
    (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩) (trace : Trace m r j cell f xs u)
    (live : u.tasks.read i = some (.live tag q))
    (call : request (refs .poll mu (counter j cell)) cell (f .poll) k = some (m.dispatch q))
    (poll : Fire m u i tag (m.dispatch q) (.running v)) :
    Reachable m (.running r) (.running v) ∧
    v.tasks.read i = some (.live tag (k 46 (word (total xs)))) ∧
    v.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ := by
  obtain ⟨steps,found⟩ := measured machine pos read zero trace
  have done := (issued (k := k) machine found (identified (read .poll) mu cell pos)).mp
    ⟨_,call,poll⟩
  refine ⟨.step steps (.schedule live poll),?_⟩
  cases done
  exact ⟨continued,contents⟩

#print axioms measured
#print axioms atPoll
end Makoto.S1.EchoCounter
