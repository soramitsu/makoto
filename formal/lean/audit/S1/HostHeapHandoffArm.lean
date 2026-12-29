import HostHeapHandoffLeave

/-! The caller can alternate alias operations and handoffs. Each
    checked callee contributes its actual body length to the time
    bound. Its returned slots contain exactly the retained aliases. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {code : Block} {ids slots : List Nat} {n tick fid site count : Nat}
    {loc : Span} {w z : Window} {cell : Cell}

theorem arm (pos : machine.rest w = code)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (ret : f.ret = .Unit) (fit : fits p false 64 a.ty cell.value = true)
    (ok : cost p f a slots code = some count)
    (safe : Good (handles f cell n ids slots)) :
    Run p f a o (point fid w [.block z] tick) (home (handles f cell n ids slots))
      (home (Alias.ended f cell.ids n ids)) (tick + count + 1) (count + 2) := by
  induction code generalizing w slots tick count with
  | nil =>
    simp only [cost] at ok
    split at ok <;> try contradiction
    rename_i empty
    have := List.isEmpty_iff.mp empty
    subst slots
    cases ok
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop pos safe rfl (Nat.le_succ _) (leave found tail ret safe rfl rfl)
  | cons stmt rest ih =>
    obtain ⟨op,site,sp⟩ := stmt
    obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
    simp only [cost] at ok
    cases userOp : user op with
    | none =>
      simp only [userOp,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨ns,checked,k,more,rfl⟩ := ok
      obtain ⟨eff,plain,_,noBranch,noReturn,empty⟩ :=
        Alias.progress (n := n) (ids := ids) checked fit o site sp
      have kept := effectKept safe eff
      have run := ih (tick := tick+1) after more kept.1
      have reply := carried (f := f) (active := none) eff userOp noBranch noReturn
      rw [← Nat.add_assoc tick 1 k, Nat.add_comm 1 k]
      exact ordinary (saved := []) pos found reply noBranch kept Alias.view.2.2.2.2
        empty plain (by omega) run
    | some pair =>
      obtain ⟨i,j⟩ := pair
      have := direct userOp
      subst op
      simp only [userOp,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨body,checked,k,more,rfl⟩ := ok
      obtain ⟨on,_,g,_,_,_,fn,_,_,_,space,_⟩ := recipient checked
      have held := (pushed fn space on safe).2.2.1
      have run := ih (tick := tick+1+body) after more held
      rw [← Nat.add_assoc tick (1+body) k,← Nat.add_assoc tick 1 body,
        show 1+body+k+2 = k+2+body+1 by omega]
      exact invoke pos found fit safe checked (by omega) run

#print axioms arm
end Makoto.S1.HostReserve.Shared.Handoff
