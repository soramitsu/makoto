import HostWorkerReserveSurvey

/-! Bound the search by a caller-supplied absolute ceiling. Try
    increasing allowances from the measured demand through that
    ceiling. Every trial uses its own full replay and interval. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener
open Listener.Configured (activeAt)
open Listener.Segments (room tables)
variable {bs : List UInt8} {a : HostBox.Request emptyObs} {ds : List (Nat × Bool)}
    {minimum slice extra : Nat} {base : Mutex.Machine} {r t : Table} {q : Start}

def levels (low high : Nat) : Nat → List Nat
  | 0 => [high]
  | fuel+1 =>
    if low < high then low :: levels (min high (2*low)) high fuel else [high]

def prices (low high : Nat) : List Nat :=
  if low ≤ high then levels low high (Nat.log2 high+1) else []

theorem limits {low high : Nat} (seen : k ∈ prices low high) : low ≤ k ∧ k ≤ high := by
  unfold prices at seen
  split at seen <;> try contradiction
  rename_i le
  generalize Nat.log2 high+1 = fuel at seen
  induction fuel generalizing low with
  | zero => simp [levels] at seen;omega
  | succ fuel ih =>
    rw [levels] at seen
    split at seen
    · rcases List.mem_cons.mp seen with rfl|mem
      · omega
      have := ih (by omega) mem
      omega
    simp at seen
    omega

theorem last {low high : Nat} (le : low ≤ high) : high ∈ prices low high := by
  rw [prices,if_pos le]
  generalize Nat.log2 high+1 = fuel
  clear le
  induction fuel generalizing low with
  | zero => simp [levels]
  | succ fuel ih =>
    rw [levels]
    split
    · exact .tail _ ih
    simp

abbrev Result := Schema.Program × Start × Raw.Budget × Table

def trial (bs : List UInt8) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (b : Raw.Budget) (ds : List (Nat × Bool)) (k : Nat) : Option Result := do
  let big := atStep b k
  let (p,q,t) ← Configured.replay bs a minimum slice big ds
  let model := activeAt p a minimum slice big
  guard ((tables p big model (room big t) t).all fun v =>
    Segments.progress p big model v && serviced p big model v)
  return (p,q,big,t)

def reserve (bs : List UInt8) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (b : Raw.Budget) (ds : List (Nat × Bool)) (cap : Nat) : Option Result := do
  let (p,_,r) ← Configured.replay bs a minimum slice b ds
  let fee ← survey p b (activeAt p a minimum slice b) r
  (prices fee cap).findSome? (trial bs a minimum slice b ds)

#print axioms limits
#print axioms last
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
