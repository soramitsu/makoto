import HostHeapConsumeHandles

/-! Execute every populated-arm instruction and pop back to the
    continuation saved by the switch. No alias may reach the join. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {code : Block} {ids slots paid : List Nat} {n tick fid site : Nat}
    {loc : Span} {w z : Window} {cell : Cell}

theorem arm (pos : machine.rest w = code)
    (tail : machine.rest z = [⟨.Return none,site,loc⟩])
    (ret : f.ret = .Unit) (fit : fits p false 64 a.ty cell.value = true)
    (ok : Alias.scan p f a slots code = true)
    (safe : Good (handles f cell n ids paid slots)) :
    Run p f a o (pc fid w [.block z] [] tick) (home (handles f cell n ids paid slots))
      (tick + code.length + 1) (code.length + 2)
      (ends (ended f (cell.ids ++ paid) n ids)) := by
  induction code generalizing w slots tick with
  | nil =>
    simp only [Alias.scan,List.isEmpty_iff] at ok
    subst slots
    obtain ⟨_,found,_⟩ := StaticBox.Series.head tail
    exact pop pos safe rfl (Nat.le_succ _) (leave found tail ret safe rfl rfl)
  | cons stmt rest ih =>
    obtain ⟨op,site,sp⟩ := stmt
    obtain ⟨next,found,after⟩ := StaticBox.Series.head pos
    simp only [Alias.scan,Option.any_eq_true] at ok
    obtain ⟨ns,checked,more⟩ := ok
    obtain ⟨eff,plain,_,noBranch,noReturn,prior⟩ :=
      progress (n := n) (ids := ids) (paid := paid) checked fit o site sp
    have kept := effectKept safe eff
    have run := ih (tick := tick+1) after more kept.1
    have reply := callerEffect eff noReturn plain
    have debt : (handles f cell n ids paid slots).data.store.retired <:+
        (handles f cell n ids paid ns).data.store.retired := by
      rw [prior,view.2.1]
      split
      · exact List.suffix_append _ _
      exact List.suffix_refl _
    rw [List.length_cons,show tick+(rest.length+1) = tick+1+rest.length by omega]
    exact ordinary pos found reply noBranch (validStep kept view.2.2.2.2 debt)
      kept.1 (by simp [home,view.2.2.2.1]) plain (by omega) (fun _ _ h => h) run

#print axioms arm
end Makoto.S1.HostReserve.Shared.Consume
