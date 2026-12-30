import HostTypedSegment
import HostTypedShift
import HostLockSwitch
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

open Raw.Full (Value)
variable {fid : Nat} {args : List Value} {input : Raw.Full.Calls.Oracle}
    {out : Raw.Full.Calls.Good} {pool : Pool Value}

/-- The isolated run starts at zero. The pool already charged
    earlier tasks. Extend the shared step budget by exactly that
    amount, keeping the same depth, read stream and local reply list. -/
theorem worker (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Value) (others : Nat → Option (Raw.Config Raw.Window))
    (live : pool.stop = .live) :
    ∃ q, Raw.beginAt Raw.machine p fid = some q ∧
      run Raw.machine p {b with steps := b.steps + pool.spent} codes
        (active pool others {q with ticks := pool.spent})
        (supply Raw.Full.unit out.value out.choices) =
      finished codes pool others out.value (out.state.ticks + pool.spent) := by
  obtain ⟨f,q,m,begins,done⟩ := Raw.Full.Calls.opened ok
  have hit := begins.2.2.1
  have zero : q.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    rfl
  refine ⟨q,hit,?_⟩
  have lifted := segment Raw.Full.Calls.lawful (plain _ _ _) (shift done pool.spent)
    codes pool others Raw.Full.unit live
  simpa only [zero,Nat.zero_add] using lifted

theorem stored (ok : Raw.Full.Calls.enter p fid args b n input = .success out)
    (codes : Codes Value) (x : System Raw.Window Value)
    (live : x.pool.stop = .live) (clear : x.pool.locks = [])
    (fresh : x.stack x.pool.current.id = Raw.beginAt Raw.machine p fid) :
    let y := run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x
      (supply Raw.Full.unit out.value out.choices)
    y.pool = finish codes {x.pool with spent := out.state.ticks + x.pool.spent} out.value ∧
    y.pool.stop ≠ .invalid ∧ y.stack x.pool.current.id = none ∧
    (∀ i, i ≠ x.pool.current.id → y.stack i = x.stack i) := by
  obtain ⟨q,hit,exec⟩ := worker ok codes x.stack live
  have ne : supply Raw.Full.unit out.value out.choices ≠ [] :=
    List.ne_nil_of_length_pos (executes ok codes x.pool.seed).1
  dsimp only
  rw [resume codes _ ne live (fresh.trans hit),exec]
  let charged := {x.pool with spent := out.state.ticks + x.pool.spent}
  refine ⟨rfl,?_,by simp [finished],fun i other => ?_⟩
  · intro bad
    exact ((Registry.LockStack.workerInvalid (c := codes) (s := charged)
      live out.value).mp bad).2 clear
  · simp [finished,other]

#print axioms worker
#print axioms stored
end Makoto.S1.Cooperative.Network.Typed
