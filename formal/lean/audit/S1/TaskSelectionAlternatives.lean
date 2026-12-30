import TaskSelectionAnswers

/-! A local enumeration and the scheduler's relational firing rules
    give exactly the same successor states. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

theorem exactAt (ok : Exact m b) (dispatch : m.dispatch q = a)
    (made : alternatives m b r i t q a = some xs) :
    out ∈ xs ↔ Fire m r i t a out := by
  cases a <;> try
    rw [computed (by trivial) made]
    exact simple (by trivial)
  case host reply k =>
    obtain ⟨vs,provided,rfl⟩ := Option.map_eq_some_iff.mp made
    rw [List.mem_map]
    constructor
    · rintro ⟨x,member,rfl⟩
      obtain ⟨v,yes,rfl⟩ := (ok.host _ _ _ _ dispatch provided x).mp member
      exact .host yes
    · intro step
      cases step with
      | host admitted => exact ⟨_,(ok.host _ _ _ _ dispatch provided _).mpr ⟨_,admitted,rfl⟩,rfl⟩
  case withLock j tag call =>
    rw [alternatives] at made
    cases found : readCell r j .mutex tag with
    | none =>
      rw [found] at made
      cases made
      constructor
      · simp
      · intro step
        cases step with
        | withLock read _ | lockFault read _ => rw [readCell_iff.mpr read] at found; contradiction
    | some old =>
      rw [found] at made
      obtain ⟨results,provided,rfl⟩ := Option.map_eq_some_iff.mp made
      rw [List.mem_map]
      have list := ok.lock _ _ _ _ _ _ dispatch provided
      constructor
      · rintro ⟨result,h,rfl⟩
        obtain ⟨oracle,body⟩ := (list _).mp h
        cases result with
        | error => exact .lockFault (readCell_iff.mp found) body
        | ok value =>
          obtain ⟨new,v⟩ := value
          exact .withLock (readCell_iff.mp found) body
      · intro step
        cases step with
        | withLock read body | lockFault read body =>
          rw [readCell_iff.mpr read] at found
          cases found
          exact ⟨_,(list _).mpr ⟨_,body⟩,rfl⟩
  case spawn tag child k =>
    cases Option.some.inj made
    constructor
    · intro mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .spawnNo
      · exact .spawnYes
    · intro step
      cases step <;> simp [fork]

#print axioms exactAt
end Makoto.S1.Tasks.Selection.Terminal.Search
