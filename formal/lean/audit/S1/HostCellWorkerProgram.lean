import HostCellWorkerAction

/-! Every eleven continuing scheduler choices from setup include the
    worker's first read. A nonpositive reply also closes the socket and
    changes the counter in that same scheduler turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
    {header launch z child : Start} {f : Func} {out : Goal.Out}
    {deny accept finalN finalY : Post.Config}

theorem resident (s : Chain) (o : Heap.Oracle) :
    (s.finished o).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by rfl

theorem readback (b : EchoStart.Body) : EchoStart.read b.code = some b := by rfl

theorem scheduled [Meaning] {decl : Func} {loc : Nat → Span} {code : Raw.Block}
    {sites : EchoCounter.Site → Stmt}
    (input : Accept.inspect p = some (s,header,launch,z,child))
    (check : EchoParent.Launch.inspect p = some (f,out))
    (no : Post.validate p z (Post.selected false) = some (deny,finalN))
    (yes : Post.validate p z (Post.selected true) = some (accept,finalY))
    (ok : EchoHandoff.verify p = true) (close : EchoClose.Bundle p decl loc code sites)
    (accepted : EchoClose.accepts p = true)
    (path : Nat → Table) (ids : Nat → Nat) (startEq : path 0 = s.firstPool)
    (moves : ∀ i, i < 11 → Choices.Chosen (Choices.machine p o (service p))
      (path i) (ids i) (.running (path (i+1)))) :
    o 0 = true ∧ o 1 = true ∧ path 7 = incoming s o launch ∧
    ∃ b w i, Child.Dispatch p decl b z root.budget cells 1 0 child w ∧
      7 ≤ i ∧ i < 11 ∧ ids i = 2 ∧ (path i).tasks.read 2 = some (.live 14 w) ∧
      (path i).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
      if 0 < (first w).status then
        ∃ t, EchoHandoff.Opened initial t 1 (EchoStart.bytes 4096) 0 1 (first w) ∧
          receive p w = some (false,opened w b t) ∧
          path (i+1) = (path i).resume 2 14 (opened w b t)
      else
        ∃ t, EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 0 ∧
          receive p w = some (true,stopped w b t) ∧
          path (i+1) = ((path i).resume 2 14 (continuation w b t 35 (EchoCounter.word 0))).replaceCell 2
            (some ⟨.atomic,3,EchoCounter.word 1⟩) := by
  obtain ⟨one,two,eq,g,b,sp,w,i,worker,d,lo,hi,id,same,live,fire⟩ :=
    Choices.program input check no yes path ids startEq moves
  have initialWord : (path i).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
    rw [same,resident]
  obtain ⟨g',frame,sender,b',_,_,_,point⟩ := EchoHandoff.verified ok
  cases Option.some.inj (close.worker.symm.trans worker.receive.worker)
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := readback b
  rw [sameCode,readback] at sameBody
  cases sameBody
  cases Option.some.inj (close.body.symm.trans worker.body)
  exact ⟨one,two,eq,b,w,i,d,lo,hi,id,live,initialWord,(action d point ok close accepted initialWord).mp fire⟩

#print axioms resident
#print axioms readback
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
