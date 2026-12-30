import HostHeapConsumeExecute

/-! Compose the actual direct call, the checked exporting producer
    and the consuming continuation. The only block pop occurs in the
    caller. Its charge is one unit of fuel and no instruction tick. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Export (inputs)

def ticks (j : Job) (o : Heap.Oracle) (base : Nat) :=
  1 + j.body.length + 1 + charged j o base + 1

def start (j : Job) (fid : Nat) := pc fid (machine.start j.caller.code) [] [] 0

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle} {j : Job}
    {args : List Full.Value} {base fid tick site : Nat} {r : Export.Inventory} {s : State}
    {x y : Window} {code : Block} {sp : Span} {op : StmtKind}

theorem execution (sel : Checked p a f j) (ok : Static.Admissible p f args)
    (fuel : Nat) :
    Run p f a o (start j fid) (home (initial (inputs f args) base fuel))
      (ticks j o base) (ticks j o base+1) (delivered p a o f j args base) := by
  obtain ⟨ran,valid,safe⟩ := pushed (o := o) (n := base) (fuel := fuel) sel ok
  obtain ⟨h,scanned⟩ := producer sel
  have good := delegated sel ok
  have inv := Export.ready (o := o) h good base fuel
  have later := execute (fid := fid) (tick := 1) sel good inv (machine.init j.body) scanned
  have pos := machine.init j.caller.code
  have found : machine.fetch (machine.start j.caller.code) =
      some (⟨j.caller.send,j.caller.init.1,j.caller.init.2⟩,⟨j.caller.code,1⟩) := rfl
  rw [show ticks j o base+1 = charged j o base+3+j.body.length+1 by unfold ticks;omega]
  refine advance (rest := j.caller.code.tail) (mark := .call) pos found ran
    (by simp [Caller.send]) valid safe ?_ rfl ?_ (by unfold ticks;omega)
    (fun _ _ hit => earlier hit) later
  · simp [home,inner,initial,BoxOracle.initial]
  intro b deep time
  rw [Static.fetched' (k := []) rfl found time rfl]
  unfold Caller.send
  rw [Calls.planCall rfl sel.slot sel.found]
  have low : ¬ (pc fid (machine.start j.caller.code) [] [] 0).saved.length + 1 ≥ b.depth := by
    change ¬ 0 + 1 ≥ b.depth
    omega
  simp only [act,low,if_false]
  rfl

#print axioms execution
end Makoto.S1.HostReserve.Shared.Consume
