import HostCellFiniteSetup

/-! Execute the six scheduled shared-cell transitions in the original
    task table. The post-constructor code inherits both resident cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def choose (p : Schema.Program) (q : Start) (kind : Tasks.Kind) : Act :=
  match unwrap p budget q kind with
  | some (u,none) => .next u
  | some (_,some v) => .ret v
  | none => .fault .invalid

def machine (p : Schema.Program) (rest : Start → Act) : Mutex.Machine where
  dispatch q :=
    if (q.aux 14).isSome then choose p q .atomic else
    if (q.aux 9).isSome then choose p q .mutex else
    if (q.aux 12).isSome then (counterAct p budget grant q 3).getD (rest q)
    else (Mutex.dispatch p budget grant q).getD (rest q)
  wrap _ := AtomicWords.add

variable {p : Schema.Program} {s : Chain}

theorem Setup.reached (h : Setup p s) (rest : Start → Act) :
    Tasks.Reachable (machine p rest) (.running s.firstPool) (.running (s.finished grant)) := by
  let m := machine p rest
  have one : m.dispatch s.first.before = issue s.first.change := by
    simp [m,machine,h.blank,prior,Mutex.dispatch,h.make]
  have two : m.dispatch (created s.first.change 1) = .next (s.first.sent grant) := by
    have act := (Mutex.next (j := 1) h.make (by decide) h.wrap h.vacant grant).2
    have empty (i : Nat) (ne : i ≠ 8) : (created s.first.change 1).aux i = none := by
      simp [created,setSlot,ne,h.moved,prior]
    simp only [m,machine,empty 14 (by decide),empty 9 (by decide),empty 12 (by decide),
      Option.isSome_none,Bool.false_eq_true,ite_false,act]
    rfl
  let r := fresh s.firstPool s.first.change
  have first : Tasks.Step m (.running s.firstPool) (.running r) := by
    have initial : s.firstPool.tasks.read 1 = some (.live 10 s.first.before) := rfl
    apply Tasks.Step.schedule initial
    rw [one]
    exact .newCell
  have second : Tasks.Step m (.running r) (.running (s.first.pool grant)) := by
    have active : r.tasks.read 1 = some (.live 10 (created s.first.change 1)) := rfl
    apply Tasks.Step.schedule active
    rw [two]
    exact .next
  have third : Tasks.Step m (.running (s.first.pool grant)) (.running (s.resumed grant)) := by
    have live : (s.first.pool grant).tasks.read 1 = some (.live 10 (s.first.sent grant)) := rfl
    apply Tasks.Step.schedule live
    have clear : (s.first.sent grant).aux 14 = none := by
      simp [Ticket.sent,output,published,created,setSlot,h.moved,prior]
    have hit : ((s.first.sent grant).aux 9).isSome = true := rfl
    simp only [m,machine,clear,Option.isSome_none,Bool.false_eq_true,ite_false,hit,ite_true,choose,h.first]
    exact .next
  have here : (s.resumed grant).tasks.read 1 = some (.live 10 (s.mid grant)) := rfl
  have empty : (s.mid grant).aux 14 = none := by rw [h.middle]; rfl
  have nextEmpty : (s.mid grant).aux 9 = none := rfl
  have kept : ((s.mid grant).aux 12).isSome = true := rfl
  have pos : 0 < (s.resumed grant).cells.next := by change 0 < 2; decide
  obtain ⟨a,_,b⟩ := counterActions h.path pos grant 3
  obtain ⟨add,bind,_⟩ := counterSteps (m := m) (o := grant) (counterTag := 3)
      h.path here pos (by
        simp only [m,machine,empty,nextEmpty,kept,Option.isSome_none,Bool.false_eq_true,ite_false,
          ite_true,a,Option.getD_some]) (by
        let t := register (s.mid grant) s.ctrl (s.resumed grant).cells.next
        have x : t.aux 14 = none := empty
        have y : t.aux 9 = none := nextEmpty
        have z : (t.aux 12).isSome = true := rfl
        dsimp only [t] at x y z
        simp only [m,machine,x,y,z,Option.isSome_none,Bool.false_eq_true,ite_false,
          ite_true,b,Option.getD_some])
  have last : Tasks.Step m (.running (s.post grant)) (.running (s.finished grant)) := by
    have live : (s.post grant).tasks.read 1 = some (.live 10 (s.sent grant)) := rfl
    apply Tasks.Step.schedule live
    have hit : ((s.sent grant).aux 14).isSome = true := rfl
    simp only [m,machine,hit,ite_true,choose,h.second]
    exact .next
  exact .step (.step (.step (.step (.step (.step .refl first) second) third) add) bind) last

theorem Setup.resident (h : Setup p s) :
    (s.finished grant).tasks.read 1 = some (.live 10 (s.success grant)) ∧
    (s.finished grant).cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
    (s.finished grant).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
    (s.finished grant).cells.next = 3 ∧ (s.finished grant).tasks.next = 2 := by
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  rw [← h.value]
  rfl

#print axioms Setup.reached
#print axioms Setup.resident
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
