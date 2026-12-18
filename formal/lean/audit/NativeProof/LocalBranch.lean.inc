import LocalControl
import LocalAssign

/-!
Reconstruct a descriptor path from the generated helper tests and
the direct caller. An unvisited successor in the projection is blocked.
Check the whole finite input space, including missing and extra statuses.
-/
namespace NativeProof.LocalBranch
open LocalFlags (Flags flags)
open LocalControl (Guards Tree Output run)
open LocalAssign (paths)
open LocalCode (Inputs code image)
open LocalRoute (program)
open LocalPlan (Row)

def tree : Tree :=
@tree@

def decision (site : Nat) (b : Bool) := (site, if b then 1 else 0)

def denied (x : Flags) := x.ok == some false

-- Reference schedule, separate from the projected register program.
def guards (x : Flags) : Guards :=
  [decision 1 x.insert] ++
  (if x.insert then
     [decision 2 x.hit] ++
     (if x.hit then [] else [decision 4 (denied x), decision 5 (denied x), decision 6 (denied x)]) ++
     [decision 7 x.hit, decision 8 (!denied x)]
   else [decision 3 x.hit]) ++
  [decision 9 x.hit, decision 10 (!x.insert), decision 11 x.hit]

def expected (x : Flags) : Output :=
  ⟨denied x, x.hit, guards x, paths[x.kind]?.getD []⟩

def execute (x : Flags) := run x {} tree

theorem complete (x : Flags) :
    execute x = if x.valid then some (expected x) else none := by
  rcases x with ⟨op, hit, _ | ok⟩
  · cases op <;> cases hit <;> decide +kernel
  · cases op <;> cases hit <;> cases ok <;> decide +kernel

theorem accepted (x : Flags) : (execute x).isSome = x.valid := by
  rw [complete]
  split <;> simp_all

-- Exact instruction agreement is stronger than equality of computed
-- words, which can coincide even when they have different sources.
theorem select (r : Row) (x : Flags) (env : Inputs)
    (valid : x.valid = true) (kind : x.kind = r.kind) :
    ∃ out, execute x = some out ∧ out.guards = guards x ∧ out.previous = x.hit ∧
      out.error = denied x ∧ out.path = (program r).map code ∧
      LocalCode.run env [] out.path = some ((program r).map (image env)) := by
  have small : x.kind < 5 := by
    rcases x with ⟨op, hit, _ | ok⟩
    · cases op <;> cases hit <;> first | decide | contradiction
    · cases op <;> cases hit <;> cases ok <;> first | decide | contradiction
  obtain ⟨path, ran⟩ := LocalAssign.execute r env (kind ▸ small)
  rw [path, Option.bind_some] at ran
  refine ⟨expected x, by rw [complete, if_pos valid], rfl, rfl, rfl, ?_⟩
  simp only [expected, kind, path, Option.getD_some]
  exact ⟨trivial, ran⟩

def log := flags.map guards
def count (site : Nat) :=
  let hits := log.flatten.filter (fun a => a.1 == site)
  (hits.length, (hits.filter (fun a => a.2 == 1)).length)

theorem coverage :
    log.length = 35 ∧ log.flatten.length = 262 ∧
    (List.range 11).map (fun n => count (n+1)) =
      [(35,21),(21,6),(14,10),(15,5),(15,5),(15,5),(21,6),(21,16),(35,16),(35,14),(35,16)] := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``complete
  checkNativeProofAxioms ``accepted
  checkNativeProofAxioms ``select
  checkNativeProofAxioms ``coverage

end NativeProof.LocalBranch
