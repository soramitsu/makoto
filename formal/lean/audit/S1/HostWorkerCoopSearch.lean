import HostWorkerCoopPlan

/-! Recheck the full control prefix and every continuation under one
    fixed pair of ceilings. Both call depths, the original listener
    slices, tape and allocation stream remain unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

abbrev Result := Schema.Program × Start × Raw.Budget × Joint

def trial (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b high : Raw.Budget) (ks : List Choice)
    (n limit : Nat) : Option Result := do
  let big := atStep b limit
  let (p,q,t) ← Signal.check bs a minimum slice big high ks
  guard (Tree.finish p big high (activeAt p a minimum slice big) n t)
  return (p,q,big,t)

def search (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b d : Raw.Budget) (ks : List Choice)
    (n cap listener : Nat) : Option Result := do
  guard (d.steps ≤ listener)
  let high := atStep d listener
  let (p,_,s) ← Signal.check bs a minimum slice b d ks
  let fee ← survey p b d high (activeAt p a minimum slice b) n s
  guard (0 < fee)
  (prices (max b.steps (fee-1)) cap).findSome? (trial bs a minimum slice b high ks n)

theorem sufficient {cap listener : Nat}
    (le : d.steps ≤ listener) (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (bill : survey p b d (atStep d listener) (activeAt p a minimum slice b) n s = some fee)
    (positive : 0 < fee) (fits : max b.steps (fee-1) ≤ cap)
    (final : (trial bs a minimum slice b (atStep d listener) ks n cap).isSome = true) :
    (search bs a minimum slice b d ks n cap listener).isSome = true := by
  simp [search,le,hit,bill,positive,guard,List.isSome_findSome?]
  exact ⟨cap,Refill.Automatic.last fits,final⟩

#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
