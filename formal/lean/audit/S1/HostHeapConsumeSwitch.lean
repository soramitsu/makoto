import HostHeapConsumeBranch

/-! Recompose the switch, the selected arm, the block pop and the
    outer return. The producer supplies the actual option receipt. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job} {o : Heap.Oracle}
    {s : State} {w z : Window} {fid tick : Nat} {c : Option Cell}

theorem switchRun (sel : Checked p a f j)
    (fit : (c.all fun cell => cell.value.live && fits p false 64 a.ty cell.value) = true)
    (pos : machine.rest w = j.caller.code.tail)
    (found : machine.fetch w = some (⟨j.caller.branch,j.caller.test.1,j.caller.test.2⟩,z))
    (tail : machine.rest z = [⟨.Return none,j.caller.ret.1,j.caller.ret.2⟩])
    (valid : Good (installed f j.caller.dst s c)) :
    Run p f a o (pc fid w [] [] tick) (home (installed f j.caller.dst s c))
      (tick+1+(choice j.caller c.isSome).length+1) ((choice j.caller c.isSome).length+3)
      (ends (used f s c)) := by
  obtain ⟨chosen,observed⟩ := branch (s := s) (c := c) (o := o) sel
  have kept := chooseKept valid chosen
  have final := resume (tick := tick+1) (fid := fid) (o := o) sel fit tail kept.1
  let dst := pc fid (machine.start (choice j.caller c.isSome)) [.block z] [] (tick+1)
  have room : dst.ticks ≤ tick+1+(choice j.caller c.isSome).length+1 := by
    change tick+1 ≤ tick+1+_+1
    omega
  refine precede (d := dst) (t := home (taken f j.caller s c))
    (advice := {arm := if c.isSome then 0 else 1}) (mark := .enter)
    ?_ ?_ (validStep kept ?_ ?_) kept.1 room ?_ ?_ ?_ (fun _ _ h => h) final
  · change effectAt machine (engine a o) p f _ [.block w] = _
    rw [effectAt,found]
    exact observed
  · cases c <;> simp [Full.policy,pc,StaticBox.Across.point,erase,eraseFrame,eraseCont,
      pos,Caller.code,Caller.branch,List.range_succ]
  · cases c <;> rfl
  · cases c <;> exact List.suffix_refl _
  · cases c <;> exact Nat.le_succ _
  · intro b _
    simp [spent,pc,StaticBox.Across.point,found,dst,Nat.lt_succ_iff]
  · intro b _ time
    rw [Static.fetched' (k := []) (c := pc fid w [] [] tick) (b := b) rfl found time rfl]
    cases c <;> rfl

#print axioms switchRun
end Makoto.S1.HostReserve.Shared.Consume
