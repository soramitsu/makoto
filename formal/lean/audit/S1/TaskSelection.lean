import Tasks

/-! Compute the continuing pool of a selected live thread. Host replies
    and lock outcomes require separate evidence since those two relations
    are abstract. A missing result never labels a terminal step as stuck. -/
namespace Makoto.S1.Tasks.Selection
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {Q V F : Type}

structure Choice (V : Type) where
  grant : Bool := false
  answer : Option V := none
  lock : Option (Oracle × V × V) := none

private def sameKind : Kind → Kind → Bool
  | .atomic, .atomic | .mutex, .mutex => true
  | _, _ => false

def readCell (r : Pool Q V) (j : CellId) (k : Kind) (t : Tag) : Option V :=
  match r.cells.read j with
  | none => none
  | some c => if sameKind c.kind k && c.tag == t then some c.value else none

def resultAt (r : Pool Q V) (j : TaskId) (t : Tag) : Option V :=
  match r.tasks.read j with
  | some (.done u v) => if u = t then some v else none
  | _ => none

theorem readCell_iff {r : Pool Q V} {j k t v} :
    readCell r j k t = some v ↔ r.cells.read j = some ⟨k,t,v⟩ := by
  unfold readCell
  cases r.cells.read j with
  | none => simp
  | some c =>
    obtain ⟨kind,u,x⟩ := c
    cases k <;> cases kind <;> by_cases eq : u = t <;> simp [sameKind,eq]

theorem resultAt_iff {r : Pool Q V} {j t v} :
    resultAt r j t = some v ↔ r.tasks.read j = some (.done t v) := by
  unfold resultAt
  cases r.tasks.read j with
  | none => simp
  | some a =>
    cases a with
    | live => simp
    | done u x => by_cases eq : u = t <;> simp [eq]

/-- Input duties for the two abstract actions. The current cell, including
    its tag, is fetched at the selected step. -/
def Admitted (r : Pool Q V) (c : Choice V) : Action Q V F → Prop
  | .host reply _ => ∃ v, c.answer = some v ∧ reply v
  | .withLock j t call => ∃ old o next x,
      r.cells.read j = some ⟨.mutex,t,old⟩ ∧ c.lock = some (o,next,x) ∧
      call.body old o (.ok (next,x))
  | _ => True

def fork (r : Pool Q V) (i tag t : Nat) (child : Q) (k : Option TaskId → Q)
    (grant : Bool) : Pool Q V :=
  if grant then
    {r with tasks := (r.resume i tag (k (some r.tasks.next))).tasks.push (.live t child)}
  else r.resume i tag (k none)

variable [DecidableEq V]

def next (m : Machine Q V F) (r : Pool Q V) (i tag : Nat) (c : Choice V) :
    Action Q V F → Option (Pool Q V)
  | .next q => some (r.resume i tag q)
  | .host _ k => c.answer.map fun x => r.resume i tag (k x)
  | .fault _ => none
  | .ret v => if i = mainId then none else
      some {r with tasks := r.tasks.put i (some (.done tag v))}
  | .spawn t child k => some (fork r i tag t child k c.grant)
  | .join j t k => (resultAt r j t).map fun x =>
      {r with tasks := (r.resume i tag (k x)).tasks.put j none}
  | .newCell cell k =>
      some {r.resume i tag (k r.cells.next) with cells := r.cells.push cell}
  | .intoInner j kind t k => (readCell r j kind t).map fun v =>
      (r.resume i tag (k v)).replaceCell j none
  | .withLock j t call => do
      let _ ← readCell r j .mutex t
      let (_,write,x) ← c.lock
      return (r.resume i tag (call.resume x)).replaceCell j (some ⟨.mutex,t,write⟩)
  | .atomic j t op => (readCell r j .atomic t).map fun old =>
      let (q,v) := op.commit (m.wrap t) old
      (r.resume i tag q).replaceCell j (some ⟨.atomic,t,v⟩)

variable {m : Machine Q V F} {r u : Pool Q V} {i tag : Nat} {a : Action Q V F} {c : Choice V}

private theorem mapped {α β : Type} {x : Option α} {f : α → β} {v : β}
    (eq : x.map f = some v) : ∃ w, x = some w ∧ f w = v := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y,rfl,Option.some.inj eq⟩

theorem fires (ok : Admitted r c a) (step : next m r i tag c a = some u) :
    Fire m r i tag a (.running u) := by
  cases a with
  | next => cases Option.some.inj step; exact .next
  | host =>
    obtain ⟨v,eq,yes⟩ := ok
    simp only [next,eq,Option.map_some,Option.some.injEq] at step
    subst u
    exact .host yes
  | fault => contradiction
  | ret =>
    simp only [next] at step
    split at step
    · contradiction
    · rename_i worker
      cases Option.some.inj step
      exact .finish worker
  | spawn =>
    cases Option.some.inj step
    unfold fork
    split
    · exact .spawnYes
    · exact .spawnNo
  | join =>
    obtain ⟨v,read,rfl⟩ := mapped step
    exact .join (resultAt_iff.mp read)
  | newCell => cases Option.some.inj step; exact .newCell
  | intoInner =>
    obtain ⟨v,read,rfl⟩ := mapped step
    exact .intoInner (readCell_iff.mp read)
  | withLock =>
    obtain ⟨old,o,write,x,found,answer,body⟩ := ok
    have read := readCell_iff.mpr found
    simp only [next,read,answer] at step
    cases Option.some.inj step
    exact .withLock found body
  | atomic =>
    obtain ⟨v,read,rfl⟩ := mapped step
    exact .atomic (readCell_iff.mp read)

theorem complete (ran : Fire m r i tag a (.running u)) :
    ∃ c, Admitted r c a ∧ next m r i tag c a = some u := by
  cases ran with
  | next | newCell | spawnNo => exact ⟨{},trivial,rfl⟩
  | spawnYes => exact ⟨{grant := true},trivial,rfl⟩
  | @host reply k x ok => exact ⟨{answer := some x},⟨x,rfl,ok⟩,rfl⟩
  | finish worker => exact ⟨{},trivial,by simp [next,worker]⟩
  | join done => exact ⟨{},trivial,by rw [next,resultAt_iff.mpr done]; rfl⟩
  | intoInner found | atomic found =>
    exact ⟨{},trivial,by rw [next,readCell_iff.mpr found]; rfl⟩
  | @withLock j t call old o write x found body =>
    exact ⟨{lock := some (o,write,x)},⟨old,o,write,x,found,rfl,body⟩,
      by rw [next,readCell_iff.mpr found]; rfl⟩

def select (m : Machine Q V F) (r : Pool Q V) (i : TaskId) (c : Choice V) : Option (Pool Q V) :=
  match r.tasks.read i with
  | some (.live t q) => next m r i t c (m.dispatch q)
  | _ => none

def Permitted (m : Machine Q V F) (r : Pool Q V) (i : TaskId) (c : Choice V) : Prop :=
  ∀ t q, r.tasks.read i = some (.live t q) → Admitted r c (m.dispatch q)

theorem selected_iff :
    (∃ c, Permitted m r i c ∧ select m r i c = some u) ↔
    ∃ t q, r.tasks.read i = some (.live t q) ∧ Fire m r i t (m.dispatch q) (.running u) := by
  constructor
  · rintro ⟨c,ok,move⟩
    unfold select at move
    cases active : r.tasks.read i with
    | none => simp [active] at move
    | some t =>
      cases t with
      | done => simp [active] at move
      | live tag q =>
        rw [active] at move
        exact ⟨tag,q,rfl,fires (ok _ _ active) move⟩
  · rintro ⟨t,q,active,ran⟩
    obtain ⟨choice,offer,move⟩ := complete ran
    refine ⟨choice,?_,by simp [select,active,move]⟩
    intro t' q' other
    rw [active] at other
    cases other
    exact offer

theorem step_iff :
    Step m (.running r) (.running u) ↔
    ∃ i c, Permitted m r i c ∧ select m r i c = some u := by
  constructor
  · intro h
    cases h with
    | schedule active ran => exact ⟨_,selected_iff.mpr ⟨_,_,active,ran⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨_,_,active,ran⟩ := selected_iff.mp h
    exact .schedule active ran

#print axioms selected_iff
#print axioms step_iff
end Makoto.S1.Tasks.Selection
