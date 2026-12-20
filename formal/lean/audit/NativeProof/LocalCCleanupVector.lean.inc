import LocalCCleanupPaired

/-!
The vector destructor reads capacity for the branch and, on a nonzero
capacity, reads both pointer and capacity as arguments of mk_heap_free.
The measured build separately samples the entire vector, reloads the
left operand for local_limit and emits transfer_free before deallocation.
Use the order with the original capacity read first and pointer before
extent. The extra read is a probe, not a second retained branch read.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy Inserts chain sequence)
open LocalCPrepare (Run)
open LocalCImages (Code CanOpen observe releaseSafe)
open LocalCGuardLog (localLimit limitSafe)
open LocalCTransferLog (Clock)
open LocalCLookupIO (seq prefixInserts appendEval)
open LocalCHash (load loadInserts loadEval sampleEval)
open LocalCTest (word)

abbrev Free := Nat → Nat → Code

def notifyFree (audit : Bool) (c : Clock) (free : Free) (ptr n : Nat) : Code :=
  if audit then seq (LocalCImages.release c 1 (ptr % 2^64) (n % 2^64) 1) (free ptr n)
  else free ptr n

def args (v : Visible) (a : Nat) (audit : Bool) (c : Clock) (free : Free) : Code :=
  load v a 8 fun ptr => load v (a+16) 8 (notifyFree audit c free ptr)

def select (q : Code) (taken : Int) : Code := if taken = 0 then .done () else q

def truth (cap : Nat) : Int := if cap = 0 then 0 else 1

def dropVector (v : Visible) (a : Nat) (audit : Bool) (c : Clock) (free : Free) : Code :=
  let branch := select (args v a audit c free)
  load v (a+16) 8 fun cap =>
    if audit then observe (a+16) 8 fun extra =>
      chain branch (localLimit c 41 (extra % 2^64) 0 (truth cap))
    else branch (truth cap)

variable {v : Visible} {m u : Memory} {p : Policy} {c : Clock} {free : Free}
  {a ptr n : Nat}

def Accepts (v : Visible) (free : Free) := ∀ x y, Inserts v (free x y) (free x y)

theorem argsInserted (live : CanOpen c) (all : Accepts v free) :
    Inserts v (args v a false c free) (args v a true c free) := by
  apply loadInserts
  intro x
  apply loadInserts
  intro y
  have added := releaseSafe v (fun _ => 0) (fun _ => .freed) LocalStdioEffects.initial
    live (site := 1) (addr := x % 2^64) (extent := y % 2^64) (alignment := 1)
    (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide)
  exact prefixInserts added.inserted (all x y)

theorem vectorInserted (live : CanOpen c) (row : c.row ≤ 35) (all : Accepts v free) :
    Inserts v (dropVector v a false c free) (dropVector v a true c free) := by
  have branch : ∀ x, Inserts v (select (args v a false c free) x)
      (select (args v a true c free) x) := by
    intro x
    unfold select
    split
    · exact .done
    · exact argsInserted live all
  unfold dropVector
  apply loadInserts
  intro cap
  apply Inserts.probe rfl
  intro e
  have bool : truth cap = 0 ∨ truth cap = 1 := by unfold truth; split <;> simp
  have log := limitSafe v (fun _ => 0) (fun _ => .freed) LocalStdioEffects.initial live row
    (site := 41) (left := LocalCTest.little e.reads % 2^64) (right := 0)
    (by decide) (Nat.mod_lt _ (by decide)) (by decide) bool
  exact sequence (k := select (args v a false c free)) (l := select (args v a true c free))
    log.inserted branch

theorem called (live : CanOpen c) (all : Accepts v free)
    (head : word v m a 8 = some ptr) (cap : word v m (a+16) 8 = some n)
    (run : Run v p (free ptr n) m u) :
    Paired v p m u (args v a false c free) (args v a true c free) := by
  have tail : Paired v p m u (free ptr n) (notifyFree true c free ptr n) := by
    apply Paired.before _ (Paired.retain run)
    intro g
    exact ⟨_,releaseSafe v p m g live (site := 1) (addr := ptr % 2^64) (extent := n % 2^64)
      (alignment := 1) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by decide),fun _ io => keepText io⟩
  refine ⟨argsInserted live all,?_⟩
  intro f g io
  obtain ⟨h,_,same,left,right⟩ := tail.exec f g io
  exact ⟨h,_,same,loadEval head (loadEval cap left),loadEval head (loadEval cap right)⟩

theorem vectorRun (live : CanOpen c) (row : c.row ≤ 35) (all : Accepts v free)
    (cap : word v m (a+16) 8 = some n)
    (branch : Paired v p m u (select (args v a false c free) (truth n))
      (select (args v a true c free) (truth n))) :
    Paired v p m u (dropVector v a false c free) (dropVector v a true c free) := by
  refine ⟨vectorInserted live row all,?_⟩
  intro f g io
  have bool : truth n = 0 ∨ truth n = 1 := by unfold truth; split <;> simp
  have log := limitSafe v p m g live row (site := 41) (left := n % 2^64) (right := 0)
    (by decide) (Nat.mod_lt _ (by decide)) (by decide) bool
  obtain ⟨h,_,same,left,right⟩ := branch.exec f _ (keepText (p := p)
    (ps := LocalCImages.fields 68 c 41 (n % 2^64) 0 (truth n).toNat) io)
  have raw := loadEval (k := fun d => select (args v a false c free) (truth d)) cap left
  refine ⟨h,_,same,raw,?_⟩
  simp only [dropVector,if_true]
  apply loadEval cap
  apply sampleEval cap
  exact appendEval (k := select (args v a true c free)) log.run right

run_cmd do
  checkNativeProofAxioms ``argsInserted
  checkNativeProofAxioms ``vectorInserted
  checkNativeProofAxioms ``called
  checkNativeProofAxioms ``vectorRun

end NativeProof.LocalCCleanup
