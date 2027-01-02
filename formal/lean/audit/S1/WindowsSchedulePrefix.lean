import WindowsScheduleCombined

/-! Relate an arbitrary prefix of an actual seeded execution to the
    checked histories. The Windows list history can contain other
    changes, provided its projection uses the actual order and value. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}
    {c : Codes Raw.Full.Value} {fuel : Nat}

open Lifecycle.Windows
variable {C : Type} {cur : Raw.Cursor C} {seed : Seed} {ids : List Nat}
    {xs : Tape} {u : System C Raw.Full.Value} {left : Explore.Tapes Raw.Full.Value}

theorem Completed.everyPrefix (done : Completed cur p entry b c fuel result seed)
    (part : Explore.Segment cur p b c (initial cur p entry seed) ids xs u)
    (read : Explore.Reads (tapes result) ids xs left) :
    run cur p b c (initial cur p entry seed) xs = u ∧
    ∃ ds ys t rest, xs.length + ys.length ≤ fuel ∧
      Explore.Route cur p b c u ds ys t ∧ Explore.Reads left ds ys rest ∧ Joined result t ∧
      (ids ++ ds = turns result true ∨ ids ++ ds = turns result false) ∧
      Explore.stream (ids ++ ds) (xs ++ ys) 1 = parentTape result ∧
      Explore.stream (ids ++ ds) (xs ++ ys) 2 = workerTape result := by
  obtain ⟨js,ys₀,t,rest,path,tapes,paid,order,one,two,last⟩ := done
  obtain ⟨here,_,ds,ys,rfl,rfl,tail,after⟩ := Explore.routePrefix path.1 tapes part read
  exact ⟨here,ds,ys,t,rest,by simpa using paid,tail,after,last,order,one,two⟩

theorem Completed.delivery (done : Completed cur p entry b c fuel result seed)
    (path : Explore.Route cur p b c (initial cur p entry seed) ids xs u)
    (read : Explore.Reads (tapes result) ids xs left)
    {past changes : Changes} {s t : Links.State Raw.Full.Value}
    (prior : Links.Trace Links.start past s) (next : (Numbering.decode past).next = 2)
    (room : s.last + 1 < 2^64)
    (project : changes.flatMap (actions (s.last + 1)) = orderedEvents (s.last + 1) result ids) :
    Joined result u ∧ (ids = turns result true ∨ ids = turns result false) ∧
    (Links.checkJoin s 1 result.worker.value changes = some t ↔
      Links.Trace (Links.rollback s 1) (changes.flatMap (apart (s.last + 1))) t) := by
  obtain ⟨js,ys,v,rest,ran,tapes,_,order,_,_,last⟩ := done
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Explore.unique ran.1 tapes path read
  exact ⟨last,order,orderedCopy prior next room project⟩

#print axioms Completed.everyPrefix
#print axioms Completed.delivery
end Makoto.S1.Cooperative.Network.Typed.Fork
