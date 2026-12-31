import HostTypedRejoinReady

/-! The same join instruction cannot immediately install a second value.
    Its target is fixed by the cursor and must still be unoccupied. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg : Raw.Config C}
    {s u : Calls.State} {tr tr' : Spawn.Transfer} {h h' : Handle} {id dst key target : Nat}
    {out : Calls.Good}

theorem Site.same (one : Site cur p cfg s tr h id dst)
    (two : Site cur p cfg u tr' h' key target) : dst = target := by
  obtain ⟨_,_,_,_,_,_,_,top,hit,_⟩ := one.fetch
  obtain ⟨_,_,_,_,_,_,_,next,other,_⟩ := two.fetch
  cases (List.cons.inj (top.symm.trans next)).1
  have eq := hit.symm.trans other
  simp only [Option.some.injEq,Prod.mk.injEq,Stmt.mk.injEq,StmtKind.Call.injEq] at eq
  exact eq.1.1.1

theorem consumed (ok : install cur p cfg s tr h id out = some u)
    (tr' : Spawn.Transfer) (h' : Handle) (key : Nat) (next : Calls.Good) :
    install cur p cfg u tr' h' key next = none := by
  cases again : install cur p cfg u tr' h' key next with
  | none => rfl
  | some result =>
    obtain ⟨_,one,done⟩ := installed ok
    obtain ⟨_,two,_⟩ := installed again
    cases one.same two
    obtain ⟨_,_,_,slot⟩ := two.caller
    have gap := Option.some.inj (done.placed.symm.trans slot.empty)
    have live := done.check.live
    rw [gap] at live
    simp [Raw.Full.Value.live,Raw.Full.empty,Raw.Full.Value.every,Raw.Full.filled] at live

#print axioms Site.same
#print axioms consumed
end Makoto.S1.Cooperative.Network.Typed.Rejoin
