import LocalOutputTrace
import LocalOutputPlan

/-!
Close the order check over the same five files as the process proof.
A change that leaves all file contents intact can still change which
line completed first. The schedule is fixed by the models and the
presence of the allocator preamble, independently of the journal.
-/
namespace NativeProof.LocalOutput
open LocalProcess (Files Run)
open LocalOutputTrace (check project)
open LocalOutputPlan (schedule)

structure Verified (js : List Nat) (f : Files) (r : Run) : Prop where
  order : js.map (· % 256) = schedule r.base.isSome
  count : js.length = if r.base.isSome then 2768 else 2767
  delivered : project js = f
  process : LocalProcess.Verified (project js) r
  only : ∀ other, check (schedule r.base.isSome) other f = true ↔ other = js

theorem verify {js : List Nat} {f : Files} {r : Run}
    (seen : LocalProcess.Verified f r) (ok : check (schedule r.base.isSome) js f = true) :
    Verified js f r := by
  obtain ⟨order, delivered⟩ := LocalOutputTrace.exactLines ok
  refine ⟨order, ?_, delivered, delivered.symm ▸ seen, ?_⟩
  · simpa using (congrArg List.length order).trans (LocalOutputPlan.size r.base.isSome)
  · intro other
    constructor
    · exact LocalOutputTrace.unique ok
    · rintro rfl
      exact ok

-- Even two different journal byte strings with the same five
-- projections cannot both pass for a fixed run.
theorem changed {xs ys : List Nat} {f : Files} {r : Run}
    (seen : Verified (LocalTransport.codes xs) f r)
    (x : ∀ b ∈ xs, b < 256) (y : ∀ b ∈ ys, b < 256) (edit : xs ≠ ys) :
    check (schedule r.base.isSome) (LocalTransport.codes ys) f = false := by
  cases eq : check (schedule r.base.isSome) (LocalTransport.codes ys) f with
  | false => rfl
  | true => exact (edit ((LocalTransport.injective x y).mp ((seen.only _).mp eq).symm)).elim

run_cmd do
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``changed

end NativeProof.LocalOutput
