import TaskSelectionRange

/-! Oracle relations may have infinitely many witnesses. A finite
    producer only needs to list the distinct observable results.
    Missing coverage has a separate result from an empty list. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}

structure Answers (Q V F : Type) where
  compare : Option (DecidableEq V) := none
  host : Q → Option (List Q)
  lock : Q → V → Option (List (Except F (V × V)))

variable {b : Answers Q V F}

structure Exact (m : Machine Q V F) (b : Answers Q V F) : Prop where
  host : ∀ q accepts k xs, m.dispatch q = .host accepts k → b.host q = some xs →
    ∀ y, y ∈ xs ↔ ∃ x, accepts x ∧ k x = y
  lock : ∀ q j t call old xs, m.dispatch q = .withLock j t call →
    b.lock q old = some xs → ∀ result, result ∈ xs ↔ ∃ oracle, call.body old oracle result

def closed : Answers Q V F where
  host _ := none
  lock _ _ := none

theorem exactClosed : Exact m closed :=
  ⟨by intros; contradiction,by intros; contradiction⟩

def callback (r : Pool Q V) (i t j tag : Nat) (call : Lock Q V F) :
    Except F (V × V) → State Q V F
  | .error f => .fault f
  | .ok (new,v) =>
      .running ((r.resume i t (call.resume v)).replaceCell j (some ⟨.mutex,tag,new⟩))

/-- Payloads may contain functions. Equality is needed only by an
    atomic operation here, never to schedule an ordinary instruction. -/
def direct (m : Machine Q V F) (b : Answers Q V F) (r : Pool Q V)
    (i t : Nat) : Action Q V F → Option (List (State Q V F))
  | .next y => some [.running (r.resume i t y)]
  | .fault why => some [.fault why]
  | .ret v => some [if i = mainId then .exit v else
      .running {r with tasks := r.tasks.put i (some (.done t v))}]
  | .join j tag k => some ((resultAt r j tag).map fun x => State.running
      {r with tasks := (r.resume i t (k x)).tasks.put j none}).toList
  | .newCell cell k =>
      some [.running {r.resume i t (k r.cells.next) with cells := r.cells.push cell}]
  | .intoInner j kind tag k => some ((readCell r j kind tag).map fun v =>
      State.running ((r.resume i t (k v)).replaceCell j none)).toList
  | .atomic j tag op => b.compare.map fun inst =>
      (@applyAt Q V F inst m r i t (.normal {}) (.atomic j tag op)).toList
  | _ => none

def alternatives (m : Machine Q V F) (b : Answers Q V F) (r : Pool Q V)
    (i t : Nat) (q : Q) : Action Q V F → Option (List (State Q V F))
  | .host .. => (b.host q).map fun xs => xs.map fun y => .running (r.resume i t y)
  | .withLock j tag call =>
    match readCell r j .mutex tag with
    | none => some []
    | some old => (b.lock q old).map fun xs => xs.map (callback r i t j tag call)
  | .spawn tag child k =>
    some [.running (fork r i t tag child k false),.running (fork r i t tag child k true)]
  | act => direct m b r i t act

def Simple : Action Q V F → Prop
  | .host .. | .withLock .. | .spawn .. => False
  | _ => True

variable [eqV : DecidableEq V]

theorem computed (ha : Simple a) {xs : List (State Q V F)}
    (made : alternatives m b r i t q a = some xs) :
    xs = (applyAt m r i t (.normal {}) a).toList := by
  cases a <;> try contradiction
  all_goals simp only [alternatives,direct,Option.some.injEq] at made
  case atomic =>
    obtain ⟨inst,_,rfl⟩ := Option.map_eq_some_iff.mp made
    have eq : inst = eqV := Subsingleton.elim _ _
    cases eq
    rfl
  all_goals
    subst xs
    simp only [applyAt,next,stop]
    first
    | rfl
    | split <;> simp_all

#print axioms computed

theorem simple (ha : Simple a) :
    out ∈ (applyAt m r i t (.normal {}) a).toList ↔ Fire m r i t a out := by
  rw [Option.mem_toList]
  constructor
  · exact sound (by cases a <;> first | contradiction | trivial)
  · intro go
    obtain ⟨resp,valid,ran⟩ := emitted go
    cases resp with
    | failed => cases a <;> contradiction
    | normal c => cases a <;> first | contradiction | exact ran

#print axioms exactClosed
#print axioms simple
end Makoto.S1.Tasks.Selection.Terminal.Search
