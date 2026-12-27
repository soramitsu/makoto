import EchoAtomicGuard

/-! Relate shutdown to the outstanding work, for interleavings
    respecting the association between a spawn attempt and its
    completion. A failed spawn belongs to the parent. A successful
    one belongs to the newly numbered worker. -/
namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Pending := List (Option Nat)

def reserve (before after : Nat) := if before = after then none else some before

def consume (i : Nat) (pending : Pending) : Site → Option Pending
  | .poll => if i = mainId then some pending else none
  | .failed =>
    if i = mainId ∧ none ∈ pending then some (pending.erase none) else none
  | .service =>
    if i ≠ mainId ∧ some i ∈ pending then some (pending.erase (some i)) else none

variable {Q F : Type} {m : Tasks.Machine Q V F} {r u v : Pool Q V}
  {j cell i n : Nat} {f : Site → Stmt} {xs : List Site} {a : Site}
  {waiting left : Pending}

theorem spent (ok : consume i waiting a = some left) :
    left.length + count (a::xs) = waiting.length + count xs := by
  cases a with
  | poll =>
    simp only [consume] at ok
    split at ok <;> try contradiction
    cases ok
    simp [count,increments]
  | failed | service =>
    simp only [consume] at ok
    split at ok <;> try contradiction
    rename_i valid
    cases ok
    have nonempty := List.length_pos_of_mem valid.2
    simp only [count,List.filter_cons,increments,ite_true,List.length_cons,
      List.length_erase_of_mem valid.2]
    omega

/-- An observed completed step. In particular there is no record for
    a worker merely dispatched but yet to fire. -/
inductive Account (m : Tasks.Machine Q V F) (r : Pool Q V) (j cell : Nat) (f : Site → Stmt) :
    Nat → Pending → List Site → Pool Q V → Prop where
  | start : Account m r j cell f 0 [] [] r
  | other {n w xs u v i tag q} :
      Account m r j cell f n w xs u → u.tasks.read i = some (.live tag q) →
      separate j u.cells.next (m.dispatch q) →
      (∀ t child k, m.dispatch q ≠ .spawn t child k) →
      Fire m u i tag (m.dispatch q) (.running v) → Account m r j cell f n w xs v
  | launch {n w xs u v tag q t child k} :
      Account m r j cell f n w xs u → u.tasks.read mainId = some (.live tag q) →
      m.dispatch q = .spawn t child k → Fire m u mainId tag (m.dispatch q) (.running v) →
      Account m r j cell f (n+1) (reserve u.tasks.next v.tasks.next :: w) xs v
  | complete {n w left xs u v i tag q} (a : Site) (mu : Handle) (k : K Q) :
      Account m r j cell f n w xs u → u.tasks.read i = some (.live tag q) →
      request (refs a mu (counter j cell)) cell (f a) k = some (m.dispatch q) →
      Fire m u i tag (m.dispatch q) (.running v) → consume i w a = some left →
      Account m r j cell f n left (a::xs) v

theorem reservation {tag t : Nat} {child : Q} {k : Option Nat → Q}
    (issued : Fire m u mainId tag (.spawn t child k) (.running v)) :
    (reserve u.tasks.next v.tasks.next = none ∧ v.tasks = (u.resume mainId tag (k none)).tasks) ∨
    (reserve u.tasks.next v.tasks.next = some u.tasks.next ∧
      v.tasks.read u.tasks.next = some (.live t child)) := by
  cases issued with
  | spawnNo => exact .inl ⟨by simp [reserve,Pool.resume,Table.put],rfl⟩
  | spawnYes =>
    right
    simp [reserve,Pool.resume,Table.push,Table.put]

theorem balance (run : Account m r j cell f n waiting xs u) :
    Trace m r j cell f xs u ∧ waiting.length + count xs = n := by
  induction run with
  | start => exact ⟨.start,rfl⟩
  | other _ live diff _ ran ih => exact ⟨.other ih.1 live diff ran,ih.2⟩
  | launch _ live issued ran ih =>
    exact ⟨.other ih.1 live (by rw [issued]; trivial) ran,by simp only [List.length_cons]; omega⟩
  | complete a mu k _ live call ran ok ih =>
    exact ⟨.visit a mu k ih.1 live call ran,(spent ok).trans ih.2⟩

theorem shutdown {s : Store} {g : Func}
    (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩) (run : Account m r j cell f n waiting xs u)
    (accepted : s.locals[22]? = some (word n)) (limit : Raw.Data.inRange .U64 n = true)
    (loadOk : writable s 46) (cmpOk : writable s 47) :
    Reachable m (.running r) (.running u) ∧
    u.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧
    (decision g s (total xs) = .ok true ↔ waiting = []) := by
  obtain ⟨trace,eq⟩ := balance run
  obtain ⟨steps,cellOk⟩ := measured machine pos read zero trace
  refine ⟨steps,cellOk,?_⟩
  rw [allDone g accepted loadOk cmpOk limit (by omega),← List.length_eq_zero_iff]
  omega

/-- For a poll fired from an accounted prefix, read the shutdown
    decision from the very value delivered to the continuation. -/
theorem fromBytes {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoShared.safe p = true ∧ locations p = some f ∧
    ∀ (Q F : Type) (m : Tasks.Machine Q V F) (r u v : Pool Q V)
      (j cell n tag : Nat) (waiting : Pending) (xs : List Site) (s : Store)
      (g : Func) (q : Q) (mu : Handle) (k : K Q),
      m.wrap cell = AtomicWords.add → 0 < j →
      r.cells.read j = some ⟨.atomic,cell,word 0⟩ → Account m r j cell f n waiting xs u →
      s.locals[22]? = some (word n) → Raw.Data.inRange .U64 n = true →
      writable s 46 → writable s 47 → u.tasks.read mainId = some (.live tag q) →
      request (refs .poll mu (counter j cell)) cell (f .poll) k = some (m.dispatch q) →
      Fire m u mainId tag (m.dispatch q) (.running v) →
      Reachable m (.running r) (.running v) ∧
      v.tasks.read mainId = some (.live tag (k 46 (word (total xs)))) ∧
      v.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧
      (decision g s (total xs) = .ok true ↔ waiting = []) := by
  obtain ⟨p,f,unique,good,loc,read⟩ := decoded ok
  refine ⟨p,f,unique,good,loc,?_⟩
  intro Q F machine start before afterPoll id key attempts tag work log store caller frame mutex k
  intro arith pos zero run accepted limit loadOk cmpOk live call fired
  obtain ⟨steps,resume,result⟩ := atPoll arith pos read zero (balance run).1 live call fired
  exact ⟨steps,resume,result,(shutdown arith pos read zero run accepted limit loadOk cmpOk).2.2⟩

#print axioms fromBytes
#print axioms shutdown
#print axioms reservation
end Makoto.S1.EchoCounter
