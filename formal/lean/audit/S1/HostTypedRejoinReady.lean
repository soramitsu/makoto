import HostTypedRejoinInstall

/-! Derive the installation checks from the capture, a parent prefix,
    and the actual worker accounting theorem. No new inventory is
    supplied for the original parent or its suspended frames. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg first : Raw.Config C}
    {original s : Calls.State} {tr : Spawn.Transfer} {h : Handle} {id dst : Nat}
    {out : Calls.Good} {f : Func}

def Separate (s : Calls.State) (tr : Spawn.Transfer) :=
  ∀ k ∈ tr.args.flatMap Raw.Full.Value.owners, k ∉ Spawn.aliases s

theorem ready (site : Spawn.Site cur p first original tr)
    (prefixRun : Raw.Full.valid Calls.engine p f tr.parent s)
    (apart : Separate s tr) (returned : Spawn.Accounted p original tr out) :
    Agreed p s tr out := by
  have decl := site.child.declared
  simp only [Calls.declared,Bool.and_eq_true] at decl
  have worker : (out.value.owners ++ Calls.engine.gone out.memory).Perm
      (tr.args.flatMap Raw.Full.Value.owners) := by
    have both := returned.owners.trans site.parent.owners.symm
    apply List.perm_iff_count.mpr
    intro k
    have eq := List.perm_iff_count.mp both k
    simp only [List.count_append] at eq ⊢
    exact Nat.add_left_cancel eq
  have split := prefixRun.2.1.append (List.Perm.refl (tr.args.flatMap Raw.Full.Value.owners))
  exact ⟨prefixRun.1,decl.1.2,returned.live,returned.typed,returned.cleared,
    prefixRun.2.1,worker,split.nodup_iff.mpr site.parent.distinct,apart⟩

theorem resumed (site : Spawn.Site cur p first original tr)
    (prefixRun : Raw.Full.valid Calls.engine p f tr.parent s)
    (apart : Separate s tr) (returned : Spawn.Accounted p original tr out)
    (atJoin : destination cur p cfg s tr h id = some dst) :
    install cur p cfg s tr h id out = some (write s dst out) ∧
    Installed p s tr dst out (write s dst out) ∧
    (Calls.engine.books (write s dst out)).Perm (Calls.engine.books original) := by
  have pass := ready site prefixRun apart returned
  have proof := (located atJoin).install pass
  exact ⟨by simp [install,atJoin,agreement.mpr pass,guard],proof,proof.books.trans site.parent.owners⟩

theorem parent {a u v z : Raw.Config C} {mid : Calls.State} {n m : Nat} {b : Raw.Budget}
    (site : Spawn.Site cur p first original tr)
    (before : Live cur Calls.engine p f b n a tr.parent u mid)
    (after : Live cur Calls.engine p f b m v mid z s) :
    Raw.Full.valid Calls.engine p f tr.parent s := by
  have step := (Raw.Full.preserved Calls.lawful before site.parent.shape
    (List.nodup_append.mp site.parent.distinct).1).1
  exact composed step (Raw.Full.preserved Calls.lawful after step.1 step.2.2.1).1

#print axioms ready
#print axioms resumed
#print axioms parent
end Makoto.S1.Cooperative.Network.Typed.Rejoin
