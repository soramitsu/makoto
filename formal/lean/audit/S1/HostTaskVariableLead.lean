import HostTaskVariableQuiet

/-! Skipping a verified, event-free prefix subtracts exactly
    its instruction count from discovery fuel. Both path replay
    and the full requested host log agree with the suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

open Listener.Positive (steps)
variable {ys : List Nat}

structure Lead (p : Schema.Program) (b : Raw.Budget) (f : Func) (xs : List Nat)
    (q v : Start) : Prop where
  replay : ∀ ys, runPathAt b p f (xs++ys) q = runPathAt b p f ys v
  quiet : ∀ ys, seen b p f (xs++ys) q = seen b p f ys v
  scan : ∀ n, discover p b f (xs.length+n) q =
    (discover p b f n v).map (xs++·)

theorem one (hit : runPathAt b p f [i] q = some v)
    (quiet : asked p q = []) (go : stop v = false) :
    Lead p b f [i] q v := by
  obtain ⟨here,ran,recorded⟩ := head hit
  refine ⟨ran,?_,?_⟩
  · intro ys
    exact (recorded ys).trans (by rw [quiet,List.nil_append])
  intro n
  unfold stop at go
  rw [Nat.add_comm,show [i].length = 1 from rfl,discover]
  simp only [here,hit,Option.bind_eq_bind,Option.bind_some,go,Bool.false_eq_true,ite_false]
  cases discover p b f n v <;> rfl

theorem Lead.append (left : Lead p b f xs q v) (right : Lead p b f ys v w) :
    Lead p b f (xs++ys) q w := by
  constructor
  · intro zs; rw [List.append_assoc,left.replay,right.replay]
  · intro zs; rw [List.append_assoc,left.quiet,right.quiet]
  intro n
  rw [List.length_append,Nat.add_assoc,left.scan,right.scan]
  cases discover p b f n w <;> simp [List.append_assoc]

theorem ordinary (hit : steps b p f xs q = some v)
    (clear : ∀ i ∈ xs, i ≠ 32 ∧ i ≠ 50) (final : stop v = false) :
    Lead p b f xs q v := by
  induction xs generalizing q with
  | nil =>
    cases hit
    refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
    intro n
    simp
  | cons i xs ih =>
    obtain ⟨_,quiet,w,step,tail⟩ := silentStep hit
    have no : stop w = false := by
      cases xs with
      | nil =>
        cases tail
        exact final
      | cons j rest =>
        exact inactive (silentStep tail).1 (clear _ (by simp))
    exact (one step quiet no).append (ih tail (fun j h => clear j (List.mem_cons_of_mem _ h)))

#print axioms one
#print axioms Lead.append
#print axioms ordinary
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
