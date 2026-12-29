import HostMutexJoined

/-! Select the same live parent for the constructors, publications and
    option moves. Each switch uses one scheduler action for the sequence
    of Core steps checked by unwrapPath. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Act := Action emptyObs
abbrev Machine := Driver emptyObs
abbrev Table := Pool emptyObs

def choose (p : Schema.Program) (q : Start) (kind : Tasks.Kind) : Act :=
  match unwrap p root.budget q kind with
  | some (u,none) => .next u
  | some (_,some v) => .ret v
  | none => .fault .invalid

def combined (p : Schema.Program) (o : Heap.Oracle) (rest : Start → Act) : Machine where
  dispatch q :=
    if (q.aux 14).isSome then choose p q .atomic else
    if (q.aux 9).isSome then choose p q .mutex else
    if (q.aux 12).isSome then (counterAct p root.budget o q 3).getD (rest q)
    else (dispatch p root.budget o q).getD (rest q)
  wrap _ x _ := x

def Chain.firstPool (s : Chain) : Table := initial s.first.before
def Chain.resumed (s : Chain) (o : Heap.Oracle) : Table :=
  (s.first.pool o).resume 1 10 (s.mid o)
def Chain.post (s : Chain) (o : Heap.Oracle) : Table :=
  counterPool (s.resumed o) 1 10 o (s.mid o) s.ctrl s.next 3
def Chain.finished (s : Chain) (o : Heap.Oracle) : Table :=
  (s.post o).resume 1 10 (s.success o)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}

private theorem clear (h : Ready p s) (i : Nat) : s.first.before.aux i = none := by
  obtain ⟨_,_,_,_,_,_,all⟩ := (actual h.first.read).state
  rw [(all grant).blank]

private theorem clearAfter (h : Ready p s) (i : Nat) : s.first.change.after.aux i = none := by
  rw [(made h.first.first).frame]
  exact clear h i

private theorem prior (h : Ready p s) (i : Nat) (x : i ≠ 8) (y : i ≠ 9) :
    (s.first.sent o).aux i = none := by
  simp only [Ticket.sent,output,published,created,setSlot,if_neg x,if_neg y,clearAfter h]

theorem Ready.beforeChoice (h : Ready p s) (o : Heap.Oracle) (rest : Start → Act) :
    Tasks.Reachable (combined p o rest) (.running s.firstPool) (.running (s.first.pool o)) ∧
    (combined p o rest).dispatch (s.first.sent o) = choose p (s.first.sent o) .mutex := by
  have one : (combined p o rest).dispatch s.first.before = issue s.first.change := by
    simp [combined,clear h,dispatch,h.first.first]
  have two : (combined p o rest).dispatch (created s.first.change 1) = .next (s.first.sent o) := by
    have act := (next (j := 1) h.first.first (by decide) h.first.second h.first.vacant o).2
    have empty (i : Nat) (ne : i ≠ 8) : (created s.first.change 1).aux i = none := by
      simp [created,setSlot,ne,clearAfter h]
    simp only [combined,empty 14 (by decide),empty 9 (by decide),empty 12 (by decide),
      Option.isSome_none,Bool.false_eq_true,ite_false,act]
    rfl
  let r := fresh s.firstPool s.first.change
  have begin : s.firstPool.tasks.read 1 = some (.live 10 s.first.before) := rfl
  have first : Tasks.Step (combined p o rest) (.running s.firstPool) (.running r) := by
    apply Tasks.Step.schedule begin
    rw [one]
    exact .newCell
  have second : Tasks.Step (combined p o rest) (.running r) (.running (s.first.pool o)) := by
    have active : r.tasks.read 1 = some (.live 10 (created s.first.change 1)) := rfl
    apply Tasks.Step.schedule active
    rw [two]
    exact .next
  refine ⟨.step (.step .refl first) second,?_⟩
  have hit : ((s.first.sent o).aux 9).isSome = true := rfl
  simp only [combined,prior (o := o) h 14 (by decide) (by decide),Option.isSome_none,
    Bool.false_eq_true,ite_false,hit,ite_true]

theorem Ready.afterChoice (h : Ready p s) (pass : o 0 = true) (rest : Start → Act) :
    Tasks.Reachable (combined p o rest) (.running s.firstPool) (.running (s.post o)) ∧
    (combined p o rest).dispatch (s.sent o) = choose p (s.sent o) .atomic := by
  obtain ⟨arrived,phase⟩ := h.beforeChoice o rest
  have live : (s.first.pool o).tasks.read 1 = some (.live 10 (s.first.sent o)) := rfl
  have step : Tasks.Step (combined p o rest) (.running (s.first.pool o)) (.running (s.resumed o)) := by
    apply Tasks.Step.schedule live
    rw [phase]
    simp only [choose,(h.mutex pass).1]
    exact .next
  have here : (s.resumed o).tasks.read 1 = some (.live 10 (s.mid o)) := rfl
  have empty : (s.mid o).aux 14 = none := prior (o := o) h 14 (by decide) (by decide)
  have nextEmpty : (s.mid o).aux 9 = none := rfl
  have kept : ((s.mid o).aux 12).isSome = true := rfl
  have take := h.counter o
  have pos : 0 < (s.resumed o).cells.next := by change 0 < 2; decide
  obtain ⟨a,_,b⟩ := counterActions take pos o 3
  obtain ⟨add,bind,_⟩ := counterSteps (m := combined p o rest) (o := o) (counterTag := 3)
      take here pos (by
        simp only [combined,empty,nextEmpty,kept,Option.isSome_none,Bool.false_eq_true,ite_false,
          ite_true,a,Option.getD_some]) (by
        let t := register (s.mid o) s.ctrl (s.resumed o).cells.next
        have x : t.aux 14 = none := empty
        have y : t.aux 9 = none := nextEmpty
        have z : (t.aux 12).isSome = true := rfl
        dsimp only [t] at x y z
        simp only [combined,x,y,z,Option.isSome_none,Bool.false_eq_true,ite_false,
          ite_true,b,Option.getD_some])
  refine ⟨.step (.step (.step arrived step) add) bind,?_⟩
  have hit : ((s.sent o).aux 14).isSome = true := rfl
  simp only [combined,hit,ite_true]

def terminal (s : Chain) (o : Heap.Oracle) : Tasks.State Start Raw.Full.Value Raw.Full.Fault :=
  if o 0 && o 1 then .running (s.finished o) else .exit (number 2 .U8)

theorem Ready.run (h : Ready p s) (o : Heap.Oracle) (rest : Start → Act) :
    Tasks.Reachable (combined p o rest) (.running s.firstPool) (terminal s o) := by
  cases first : o 0 with
  | false =>
    obtain ⟨arrived,phase⟩ := h.beforeChoice o rest
    have live : (s.first.pool o).tasks.read 1 = some (.live 10 (s.first.sent o)) := rfl
    apply Tasks.Reachable.step arrived
    apply Tasks.Step.schedule live
    simp only [terminal,first,Bool.false_and,Bool.false_eq_true,ite_false,phase,choose,(h.early first).1]
    exact .exit rfl
  | true =>
    obtain ⟨arrived,phase⟩ := h.afterChoice first rest
    have live : (s.post o).tasks.read 1 = some (.live 10 (s.sent o)) := rfl
    apply Tasks.Reachable.step arrived
    apply Tasks.Step.schedule live
    cases second : o 1 with
    | false =>
      simp only [terminal,first,second,Bool.true_and,Bool.false_eq_true,ite_false,phase,
        choose,(h.fail first second).1]
      exact .exit rfl
    | true =>
      simp only [terminal,first,second,Bool.true_and,ite_true,phase,choose,(h.finish first second).1]
      exact .next

theorem contents (s : Chain) (o : Heap.Oracle) (h : Ready p s) :
    (s.finished o).tasks.read 1 = some (.live 10 (s.success o)) ∧
    (s.finished o).cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
    (s.finished o).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
    (s.finished o).cells.next = 3 ∧ (s.finished o).tasks.next = 2 ∧ Registry p (s.finished o) := by
  have eq := (h.first.options o).1
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · rw [← eq]
    rfl
  · have earlier := (h.first.pair o (fun _ => .fault .invalid)).typed
    have good : Registry p (s.resumed o) := earlier
    exact good.push (fun bad => by contradiction)

#print axioms Ready.run
#print axioms contents
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
