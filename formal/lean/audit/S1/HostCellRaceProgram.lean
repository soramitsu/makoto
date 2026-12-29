import HostCellRaceFork
import HostCellRacePositive

/-! An Echo scheduler result from the checked constructor pool.
    The worker can see any admitted tape. Each next task and each
    fork response is chosen by the scheduling relation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

variable {p : Schema.Program} {bs : List UInt8} {s : Chain}
  {launch z child : Start} {decl : Func} {deny accept : Post.Config}

theorem grants [Meaning] (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (tape : Tape) (o : Heap.Oracle) (one : o 0 = true) (two : o 1 = true) :
    Ends (system p tape o) 13 (.running s.firstPool) := by
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  let act := service p (Prefix.action p) tape
  have start := prelude input o act
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨one,two⟩)] at start
  obtain ⟨_,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive input fn one two refused granted act
  obtain ⟨_,_,_,close⟩ := checked.close
  cases Option.some.inj (worker.receive.worker.symm.trans close.worker)
  have h := Accept.scheduled input fn one two
  obtain ⟨_,mu,counter,_⟩ := Mutex.contents s o (Mutex.joined h.approach.joined)
  have post := (Post.fromSpawn h true granted).1
  let m := system p tape o
  let x := back z (some 2)
  let y := held z true accept
  have move : (legacy p o).dispatch x = .next y := post.dispatch h.callerId h.memory
  have next : m.dispatch x = .next y := by
    simp [m,Choices.machine,move,Choices.route]
  have stop : m.dispatch y = .fault .limit := Choices.cutoff (z := z) post.path
  have pair := (incomingOnly (s := s) (o := o) (a := launch)).fork rfl z child
  have before := pair.right w
  have after := (pair.left y).right w
  apply forced (n := 6) start
  by_cases pos : 0 < (WorkerTurn.first (Positive.withTape w tape)).status
  · obtain ⟨v,both⟩ := positive inspected ok d worker tape o pos
    refine fork rows (relax ?_) (relax (late after stop (both _ after.worker mu)))
    exact early before next stop (both _ before.worker mu) (both _ (before.left y).worker mu)
  · obtain ⟨v,go⟩ := quiet checked d worker (Prefix.action p) tape o (by omega)
    exact fork rows (finishBefore before next stop counter go) (finishAfter after stop counter go)

#print axioms grants

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
