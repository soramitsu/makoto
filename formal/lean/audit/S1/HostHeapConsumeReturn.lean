import HostHeapConsumeTransfer

/-! The return restores the actual program counter saved by Raw.step.
    The selected draw fixes the cost of the consumer's arm, even when
    the producing allocation was followed by additional requests. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def charged (j : Job) (o : Heap.Oracle) (base : Nat) :=
  (choice j.caller (o (base+j.output.draw))).length

def parent (j : Job) (fid tick : Nat) :=
  pc fid ⟨j.caller.code,1⟩ [] [] tick

def childPC (j : Job) (fid : Nat) (x : Window) (tick : Nat) :=
  pc j.caller.callee x [] [(parent j fid 0).live] tick

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle} {j : Job}
    {args : List Full.Value} {base fid tick site : Nat} {r : Export.Inventory} {s : State}
    {x y : Window} {code : Block} {sp : Span} {op : StmtKind}

theorem returning (sel : Checked p a f j) (good : Static.Admissible p j.fn args)
    (inv : Export.Aligned p j.fn a o args base r s)
    (pos : machine.rest x = [⟨op,site,sp⟩]) (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (done : Export.complete j.fn a r op = some (j.output,j.count)) :
    Run p f a o (childPC j fid x tick) (inner j s)
      (tick+1+1+charged j o base+1) (charged j o base+3+1)
      (delivered p a o f j args base) := by
  obtain ⟨c,rfl,earlierDraw,time,gone,issued,performOk,valid⟩ :=
    Export.returned (producer sel).1 good inv done
  obtain ⟨restored,safe⟩ := transfer sel gone valid
  have next := switchRun (tick := tick+1) (fid := fid) (o := o)
    (w := ⟨j.caller.code,1⟩) (z := ⟨j.caller.code,2⟩)
    sel issued.typed rfl rfl rfl safe
  rw [grant (j := j) issued] at next
  refine advance (mark := .ret) (d := parent j fid (tick+1)) pos found ?_
    (by simp [Export.leave]) restored safe (Nat.le_succ _) rfl ?_ (by omega) ?_ next
  · simp only [perform,inner,performOk]
    rfl
  · intro b _ enough
    rw [Static.fetched' (k := []) rfl found enough rfl]
    rfl
  intro xs last hit
  exact ⟨s,c,List.mem_cons_self,issued,earlierDraw,time,gone,hit⟩

#print axioms returning
end Makoto.S1.HostReserve.Shared.Consume
