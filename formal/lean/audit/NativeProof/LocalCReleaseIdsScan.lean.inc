import LocalCReleaseIdsJournal
import LocalCReleaseIdsTrace

/-!
Every pass rereads ndrops before each iteration and once at exit. The
two-iteration bound comes from the actual journal size. Exhaustion at
a true guard stops execution. The checker pass observes only during_call
on the reached path, while the three filtering passes read a full Drop.
-/
namespace NativeProof.LocalCReleaseIds
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Inserts Event)
open LocalCRecord (Code)
open LocalCHash (load loadInserts readEvent)

abbrev Body := Nat → Bool → (Bool → Code) → Code

def scan (v : Visible) (body : Body) : Nat → Nat → Bool → Code
  | 0, j, _ => load v 6984 8 fun n => if j < n then .stop else .done ()
  | fuel+1, j, first => load v 6984 8 fun n =>
      if j < n then body j first (scan v body fuel (j+1)) else .done ()

def pass (m : Memory) (step : Nat → List Event) : Nat → Nat → List Event
  | _, 0 => [readEvent m 6984 8]
  | j, n+1 => readEvent m 6984 8 :: (step j ++ pass m step (j+1) n)

def Kept (v : Visible) (body seen : Body) :=
  ∀ j first (k l : Bool → Code), (∀ b, Inserts v (k b) (l b)) →
    Inserts v (body j first k) (seen j first l)

def Executes (m : Memory) (body seen : Body) (n : Nat)
    (state : Nat → Bool) (step : Nat → List Event) :=
  ∀ j, j < n → ∀ (k l : Bool → Code) es,
    Trace m (k (state (j+1))) (l (state (j+1))) es →
    Trace m (body j (state j) k) (seen j (state j) l) (step j ++ es)

variable {m : Memory} {v : Visible} {body seen : Body} {total : Nat}
  {state : Nat → Bool} {step : Nat → List Event}

theorem scanInserts (ok : Kept v body seen) (fuel j : Nat) (first : Bool) :
    Inserts v (scan v body fuel j first) (scan v seen fuel j first) := by
  induction fuel generalizing j first with
  | zero =>
    simp only [scan]
    apply loadInserts
    intro n
    split
    · exact .stop
    · exact .done
  | succ fuel ih =>
    simp only [scan]
    apply loadInserts
    intro n
    split
    · exact ok j first _ _ (ih (j+1))
    · exact .done

theorem scanTrace (entries : Journal v m total)
    (ok : Executes m body seen total state step)
    (fuel j n : Nat) (remaining : total = j+n) (enough : n ≤ fuel) :
    Trace m (scan v body fuel j (state j)) (scan v seen fuel j (state j))
      (pass m step j n) := by
  induction fuel generalizing j n with
  | zero =>
    have empty : n = 0 := by omega
    subst n
    simp only [scan,pass]
    apply Trace.read entries.drops
    simp only [if_neg (by omega : ¬j < total)]
    exact Trace.done
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [scan,pass]
      apply Trace.read entries.drops
      simp only [if_neg (by omega : ¬j < total)]
      exact Trace.done
    | succ n =>
      have more : j < total := by omega
      simp only [scan,pass]
      apply Trace.read entries.drops
      simp only [if_pos more]
      exact ok j more _ _ _ (ih (j+1) n (by omega) (by omega))

def validate (v : Visible) : Body := fun j first k =>
  load v (slot j+8) 4 fun active =>
    if active ≠ 0 then k first else
      load v (slot j+12) 4 fun payload => if payload ≠ 0 then k first else .stop

def activeRead (m : Memory) (j : Nat) := [readEvent m (slot j+8) 4]

theorem validateKept (v : Visible) : Kept v (validate v) (validate v) := by
  intro j first k l next
  unfold validate
  apply loadInserts
  intro active
  split
  · exact next first
  apply loadInserts
  intro payload
  split
  · exact next first
  · exact .stop

theorem validateTrace (entries : Journal v m total) :
    Executes m (validate v) (validate v) total (fun _ => true) (activeRead m) := by
  intro j hj k l es next
  unfold validate activeRead
  apply Trace.read (entries.entries j hj).active
  exact next

run_cmd do
  checkNativeProofAxioms ``scanInserts
  checkNativeProofAxioms ``scanTrace
  checkNativeProofAxioms ``validateKept
  checkNativeProofAxioms ``validateTrace

end NativeProof.LocalCReleaseIds
