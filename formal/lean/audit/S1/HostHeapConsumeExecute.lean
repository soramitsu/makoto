import HostHeapConsumeReturn

/-! Every producer statement runs with the original suspended control
    frame. Its obligation is precisely the existing allocation scan.
    Exhausted stock is unreachable while a step of fuel remains. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle} {j : Job}
    {args : List Full.Value} {base fid tick site : Nat} {r : Export.Inventory} {s : State}
    {x y : Window} {code : Block} {sp : Span} {op : StmtKind}

theorem execute (sel : Checked p a f j) (good : Static.Admissible p j.fn args)
    (inv : Export.Aligned p j.fn a o args base r s) (pos : machine.rest x = code)
    (ok : Export.scan p j.fn a r code = some (j.output,j.count)) :
    Run p f a o (childPC j fid x tick) (inner j s)
      (tick+code.length+1+charged j o base+1) (charged j o base+3+code.length)
      (delivered p a o f j args base) := by
  induction code generalizing x tick r s with
  | nil => contradiction
  | cons stmt tail ih =>
    obtain ⟨op,site,sp⟩ := stmt
    obtain ⟨y,found,more⟩ := StaticBox.Series.head pos
    rw [Export.scan] at ok
    split at ok
    · rename_i empty
      rw [List.isEmpty_iff.mp empty] at pos ⊢
      exact returning sel good inv pos found ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨z,checked,later⟩ := ok
    by_cases stock : 0 < s.data.stock.length
    · obtain ⟨t,eff,ready,paid,enough,plain,noSwitch,noReturn⟩ :=
        Export.progress (site := site) (loc := sp) (producer sel).1 good inv stock checked
      have valid : Full.valid (engine a o) p f (inner j s) (inner j t) := by
        unfold Full.valid
        rw [books,books]
        exact ⟨ready.left.shaped (producer sel).1 good,(effectKept inv.good eff).2,
          ready.good.owners,paid⟩
      have rest := ih (tick := tick+1) ready more later
      rw [List.length_cons,show tick+(tail.length+1) = tick+1+tail.length by omega]
      exact ordinary pos found (childEffect eff noReturn) noSwitch valid ready.good
        enough plain (by omega) (fun _ _ h => earlier h) rest
    intro b fuel _ _ available
    change fuel ≤ s.data.stock.length at available
    have zero : fuel = 0 := by omega
    subst fuel
    exact ⟨rfl,.inr (Nat.succ_pos _)⟩

#print axioms execute
end Makoto.S1.HostReserve.Shared.Consume
