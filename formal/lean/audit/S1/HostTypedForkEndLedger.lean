import HostTypedForkEndReturn

/-! Count both exclusive and shared names at the package boundary.
    A shared parameter is unchanged. Adding its names back to the
    ordinary owner ledger cannot introduce a duplicate. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {f : Func}
    {cfg mid last start : Raw.Config Raw.Window} {s t m : Calls.State}
    {tr : Spawn.Transfer} {h : Rejoin.Handle} {i n k j fid dst : Nat}
    {store : Store} {args : List Raw.Full.Value} {seed : Seed}
    {input : Calls.Oracle} {out worker : Calls.Good}


theorem allOwners {r : Store} {v : Raw.Full.Value}
    (ready : Calls.prepare p f args = some store)
    (typedOut : Raw.Full.typed p f r = true)
    (views : ∀ i ∈ Calls.viewsOf f, r.locals[i]? = store.locals[i]?)
    (owners : (v.owners ++ (r.retired ++ Calls.seen (Calls.viewsOf f) 0 r.locals)).Perm
      (Calls.seen (Calls.viewsOf f) 0 args)) :
    (v.owners ++ r.inventory).Perm (args.flatMap Raw.Full.Value.owners) ∧
    (v.owners ++ r.inventory).Nodup := by
  obtain ⟨start,_,_,_,initial,typedIn⟩ := Calls.prepared ready
  have size : r.locals.length = store.locals.length := by
    simp only [Raw.Full.typed,Bool.and_eq_true,beq_iff_eq] at typedIn typedOut
    exact typedOut.1.trans typedIn.1.symm
  have aliases : Calls.shared (Calls.viewsOf f) 0 r.locals =
      Calls.shared (Calls.viewsOf f) 0 store.locals :=
    Calls.sharedSame size fun i mem => views i (by simpa using mem)
  have argsAt : Calls.seen (Calls.viewsOf f) 0 args =
      Calls.seen (Calls.viewsOf f) 0 store.locals := by rw [start]; simp [Calls.seenPad]
  have input : args.flatMap Raw.Full.Value.owners = store.ids := by
    rw [start]
    simp [Store.ids,Raw.Full.holesFree]
  suffices valid : (v.owners ++ r.inventory).Perm (args.flatMap Raw.Full.Value.owners) from
    ⟨valid,valid.nodup_iff.mpr initial⟩
  rw [input]
  rw [argsAt] at owners
  apply List.perm_iff_count.mpr
  intro a
  have eq := List.perm_iff_count.mp owners a
  simp only [List.count_append] at eq
  simp only [List.count_append,Store.inventory,Store.ids]
  rw [Calls.splitCount (views := Calls.viewsOf f) (n := 0),
    Calls.splitCount (xs := store.locals) (views := Calls.viewsOf f) (n := 0),aliases]
  omega

#print axioms allOwners
end Makoto.S1.Cooperative.Network.Typed.Fork
