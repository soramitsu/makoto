import FrameHeapLift
import FrameSlotEquivalence

/-! Address choices preserve the exact tagged transitions. Conversely,
    a tagged run can be realized from any heap that gives its starting
    slots. This includes finite accepting histories of arbitrary length. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open RuntimeRefinement

variable {p : Program} {f : TypedFn} {x : World} {m : Machine} {calls : Calls}

private theorem canMove (ok : Storage.next p x.read = some m) : ∃ y, Move p x y := by
  rcases x with ⟨h,st⟩
  cases st with
  | returned => cases ok
  | active n frames =>
    cases frames with
    | nil => cases ok
    | cons first rest =>
      rcases first with ⟨s,k,l⟩
      cases k with
      | nil => cases ok
      | cons c k =>
        simp only [World.read,State.read,List.map_cons,Frame.read] at ok
        cases c with
        | block stmts pc =>
          by_cases atEnd : pc = stmts.length
          · subst pc
            exact ⟨_,.block⟩
          simp only [Storage.next,atEnd,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
          obtain ⟨_,_,_,hit,_,charged,ran⟩ := ok
          obtain ⟨_,_,acted⟩ := dispatchExists (r := ⟨rest,[]⟩) ran
          exact ⟨_,.instruction hit charged acted⟩
        | loop head cond body phase =>
          cases phase with
          | top =>
            obtain ⟨_,charged,_⟩ := Option.bind_eq_some_iff.mp ok
            exact ⟨_,.top charged⟩
          | head =>
            simp only [Storage.next,valuesRead,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
            obtain ⟨_,test,_⟩ := ok
            exact ⟨_,.head test⟩
          | body => exact ⟨_,.body⟩

theorem transition :
    Storage.next p x.read = some m ↔ ∃ y, Move p x y ∧ y.read = m := by
  constructor
  · intro ok
    obtain ⟨y,moved⟩ := canMove ok
    exact ⟨y,moved,Option.some.inj ((advance moved).symm.trans ok)⟩
  · rintro ⟨_,moved,rfl⟩
    exact advance moved

theorem projectedUnique {y z : World} (first : Move p x y) (second : Move p x z) :
    y.read = z.read := Option.some.inj ((advance first).symm.trans (advance second))

theorem blocked (p : Program) (x : World) :
    Storage.next p x.read = none ↔ ∀ y, ¬ Move p x y := by
  constructor
  · intro none y moved
    have yes := advance moved
    rw [none] at yes
    contradiction
  · intro no
    cases result : Storage.next p x.read with
    | none => rfl
    | some m =>
      obtain ⟨y,step⟩ := canMove result
      exact False.elim (no y step)

theorem recover (ok : Terminates (Storage.driver p f) m) (viewEq : x.read = m) :
    Terminates (driver p f) x := by
  induction ok generalizing x with
  | endAt done =>
    obtain ⟨n,finals,rfl⟩ := done
    rcases x with ⟨h,st⟩
    cases st with
    | active => cases viewEq
    | returned =>
      cases viewEq
      exact .endAt ⟨_,_,rfl⟩
  | next edge _ ih =>
    rcases edge with rfl | go
    · exact ih viewEq
    rw [← viewEq] at go
    obtain ⟨y,moved,same⟩ := transition.mp go
    exact .next (.inr moved) (ih same)

theorem histories :
    Terminates (driver p f) x ↔ Terminates (Storage.driver p f) x.read :=
  ⟨history,fun done => recover done rfl⟩

theorem equivalent : covered p f calls ↔ Storage.covered p f calls := by
  refine ⟨tagged,?_⟩
  intro seen c w n yes
  obtain ⟨s,init,done⟩ := seen _ _ _ yes
  change s = start f (params c w n) at init
  subst s
  let h : Heap := ⟨fun _ => .flag false,fun _ => .flag false⟩
  exact ⟨initial h f (params c w n),⟨h,rfl⟩,recover done (initialRead _ _ _)⟩

theorem indexed : covered p f calls ↔ Cursor.agrees p f calls :=
  equivalent.trans Storage.equivalence

run_cmd do
  checkNativeProofAxioms ``transition
  checkNativeProofAxioms ``projectedUnique
  checkNativeProofAxioms ``blocked
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``indexed

end NativeProof.Frames.Storage.Memory
