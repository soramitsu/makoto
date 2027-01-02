import WindowsLaunchObserved
import WindowsLaunchObservedRoute

/-! Replay the entire typed answer stream on each cursor. The exact
    singleton observation covers every allocation oracle and offset,
    including the checked frame at every live prefix. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : HostBox.Obs} {bs : List UInt8} {depth : Nat} {p : Schema.Program}
    {req : HostBox.Request obs} {out : Result obs} {c : Codes Raw.Full.Value}

def Agrees (out : Result obs) (z : Draws.Leaf C Raw.Full.Value) : Prop :=
  z.state.pool.stop = .returned out.value ∧ z.state.pool.spent = out.state.ticks ∧
  z.order = List.replicate (answers out).length 1 ∧ z.bits = [] ∧ z.rest = script []

def Runs (cur : Raw.Cursor C) (p : Schema.Program) (req : HostBox.Request obs)
    (c : Codes Raw.Full.Value) (out : Result obs) (seed : Seed) (alloc : Nat → Bool) (n : Nat)
    (z : Draws.Leaf C Raw.Full.Value) : Prop :=
  let xs := answers out
  Draws.play cur p req.budget c xs.length (script xs) (initial cur p req.fid seed) alloc n =
    some z ∧ Agrees out z ∧
    Explore.CheckedRun cur p req.budget c req.fid seed z.order xs z.state

theorem exactRuns {z : Draws.Leaf Raw.Window Raw.Full.Value}
    (scan : Registry.check bs depth req.fid = some p)
    (tree : Draws.tree Raw.machine p req.budget c (answers out).length (script (answers out))
      (initial Raw.machine p req.fid 0) = some [z])
    (good : observed out z = true) (seed : Seed) (alloc : Nat → Bool) (n : Nat) :
    Agrees out z ∧ ∃ leaf, Draws.erase leaf = z ∧
      Runs Raw.machine p req c out seed alloc n leaf ∧
      Runs Raw.source p req c out seed alloc n (Draws.sourceLeaf Raw.machine leaf) := by
  obtain ⟨leaf,_,mem,machine,source,_⟩ := Draws.covers scan tree seed alloc n
  cases List.mem_singleton.mp mem
  obtain ⟨stop,ticks,order,_⟩ := observedIff.mp good
  obtain ⟨rest,bits,path⟩ := consumed machine order
  have model := (consumed source order).2.2
  have same : Agrees out leaf := ⟨stop,ticks,order,bits,rest⟩
  exact ⟨same,leaf,rfl,⟨machine,same,Explore.checkedRun scan path⟩,
    source,same,Explore.checkedRun scan model⟩

theorem accepted (ok : check bs depth c req = some (p,out)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Registry.check bs depth req.fid = some p ∧
    HostReserve.entry bs req = .success out ∧ HostReserve.enter p req = .success out ∧
    (∃ f, p.fns[req.fid]? = some f ∧ Static.Has p false f.ret out.value) ∧
    ∃ z, Draws.tree Raw.machine p req.budget c (answers out).length (script (answers out))
      (initial Raw.machine p req.fid 0) = some [z] ∧ Agrees out z ∧
      ∀ seed alloc n, ∃ leaf, Draws.erase leaf = z ∧
        Runs Raw.machine p req c out seed alloc n leaf ∧
        Runs Raw.source p req c out seed alloc n (Draws.sourceLeaf Raw.machine leaf) := by
  obtain ⟨scan,run,f,idx,typed,z,tree,good⟩ := checked.mp ok
  have dec : Raw.decodeAll bs = some p := by
    simp only [Registry.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at scan
    obtain ⟨_,read,_,_,rfl⟩ := scan
    exact read
  have all := exactRuns scan tree good
  exact ⟨Raw.uniqueAt dec,scan,by rw [HostReserve.entry,dec]; exact run,run,
    ⟨f,idx,Static.fitsHas typed⟩,z,tree,(all 0 (fun _ => false) 0).1,
    fun seed alloc n => (all seed alloc n).2⟩

#print axioms exactRuns
#print axioms accepted
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
