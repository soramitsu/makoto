import EchoExitControl

/-! The lock callback leaves the original worker store available.
    A stop skips the loop header. On fallthrough only the condition
    temporary changes, so the close arguments and array are retained. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw Full Goal EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

def more (rounds : Nat) := decide (rounds < 1000000)
def again (stopped : Bool) (rounds : Nat) := !stopped && more rounds
def updated (s : Store) (stopped : Bool) (rounds : Nat) :=
  if stopped then s else EchoReceive.put s 7 (bit (more rounds))

structure Ready (p : Schema.Program) (f : Func) (s : Store) (socket parent : Int)
    (rounds : Nat) (stopped : Bool) : Prop extends EchoReceive.Free s where
  shape : typed p f s = true
  socketAt : s.locals[0]? = some (number socket .I64)
  parentAt : s.locals[3]? = some (EchoCounter.word parent)
  counter : s.locals[6]? = some (number rounds .U64)
  flag : s.locals[18]? = some (bit stopped)
  tickets : clear s 33 none = true

variable {p : Schema.Program} {f : Func} {x : Point} {m : Calls.State} {s : Store}
  {a b c : Span} {obs : Machine.Obs} {socket parent : Int} {rounds : Nat} {stopped : Bool}

theorem Ready.start (h : Ready p f s socket parent rounds stopped)
    (layout : EchoClose.layout p f = true) : EchoClose.Start p f s socket parent := by
  have result := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp layout).1).1).2
  refine ⟨h.shape,h.socketAt,h.parentAt,RandomReady.destination
    (ScalarReady.snapshotModels h.shape) result,h.tickets,?_⟩
  intro j lo hi
  obtain ⟨_,last,_⟩ := EchoClose.field layout (i := 37) (ty := .Bool) (by decide)
  have same := (beq_iff_eq ..).mp (Bool.and_eq_true_iff.mp h.shape).1
  have bound : j < s.locals.length := same.symm ▸ Nat.lt_of_le_of_lt hi
    (List.getElem?_eq_some_iff.mp last).choose
  have found := List.getElem?_eq_getElem bound
  exact ⟨_,found,h.owners j _ found⟩

theorem Ready.after (h : Ready p f s socket parent rounds stopped)
    (decl : EchoReceive.localType f 7 .Bool = true) :
    Ready p f (updated s stopped rounds) socket parent rounds stopped := by
  cases stopped
  case true => exact h
  change Ready p f (EchoReceive.put s 7 (bit (more rounds))) _ _ _ _
  refine ⟨h.toFree.put _ (EchoReceive.bitFree ..),?_,?_,?_,?_,?_,?_⟩
  · simp only [EchoReceive.localType,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at decl
    obtain ⟨d,here,_,ty⟩ := decl
    have shape := h.shape
    simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
    refine ⟨by simpa [EchoReceive.put] using shape.1,fun j w e found loc => ?_⟩
    by_cases eq : 7 = j
    · subst j
      rw [here] at loc
      cases loc
      rw [EchoReceive.putAt h.toFree (by decide)] at found
      cases found
      rw [ty]; rfl
    · exact shape.2 j w e (by simpa [EchoReceive.put,eq] using found) loc
  · exact (EchoReceive.putOther (by decide : 7 ≠ 0)).trans h.socketAt
  · exact (EchoReceive.putOther (by decide : 7 ≠ 3)).trans h.parentAt
  · exact (EchoReceive.putOther (by decide : 7 ≠ 6)).trans h.counter
  · exact (EchoReceive.putOther (by decide : 7 ≠ 18)).trans h.flag
  · unfold clear
    exact List.all_eq_true.mpr fun t mem =>
      List.all_eq_true.mp h.tickets t (List.mem_filter.mp mem).1

theorem preserves (s : Store) (stopped : Bool) (rounds i : Nat) (ne : 7 ≠ i) :
    (updated s stopped rounds).locals[i]? = s.locals[i]? := by
  unfold updated
  split
  · rfl
  · exact EchoReceive.putOther ne

theorem testStep (f : Func) (c : Span) (here : s.locals[18]? = some (bit stopped)) :
    Full.perform f s (test c) = .ok {data := s,advice := {condition := stopped}} := by
  rw [test,Full.perform,Full.branch,EchoReceive.copy here
    (EchoReceive.bitLive _) (EchoReceive.bitFree _)]
  rfl

theorem nextRound (f : Func) (h : EchoReceive.Free s)
    (here : s.locals[6]? = some (number rounds .U64)) :
    Full.perform f s (.Let 7 guardValue) =
      .ok {data := EchoReceive.put s 7 (bit (more rounds))} := by
  have c : readOperand s (.Const (.Int "1000000" .U64)) =
      some (number 1000000 .U64,s) := by cbv
  have less : Full.binary .Lt (number rounds .U64) (number 1000000 .U64) =
      .ok (bit (more rounds)) := by
    change Except.ok (bit (decide ((rounds : Int) < 1000000))) = _
    by_cases bound : rounds < 1000000
    · simp [more,bound,show (rounds : Int) < 1000000 by omega]
    · simp [more,bound,show ¬(rounds : Int) < 1000000 by omega]
  refine EchoReceive.execLet f h (by decide) ?_ (EchoReceive.bitLive ..)
  rw [guardValue,compute,EchoReceive.copy here (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c,less]
  rfl

def Ran (p : Schema.Program) (x : Point) (c : Span) (m : Calls.State) (s : Store)
    (w : Effects.World) (rs : Machine.Tape obs) (rounds : Nat) (stopped : Bool) : Prop :=
  let before : Machine.Memory obs := ⟨Machine.put m s,w,rs⟩
  let after : Machine.Memory obs := ⟨Machine.put m (updated s stopped rounds),w,rs⟩
  Machine.perform p before (test c) = .ok {data := before,advice := {condition := stopped}} ∧
    if stopped then Machine.perform p before (.Break 0) = .ok {data := after}
    else Machine.perform p before (.Let 7 guardValue) = .ok {data := after} ∧
      (Machine.engine obs).branch after x.loop.cond =
        .ok {data := after,advice := {condition := more rounds}}

theorem runs (shape : Shape x a b c) (who : EchoReceive.Caller p f m)
    (h : Ready p f s socket parent rounds stopped) (w : Effects.World) (rs : Machine.Tape obs) :
    Ran p x c m s w rs rounds stopped := by
  refine ⟨EchoReceive.ordinary who rfl (testStep f c h.flag),?_⟩
  cases stopped
  case true =>
    exact EchoReceive.ordinary who rfl (show Full.perform f s (.Break 0) =
      .ok {data := s} from rfl)
  simp only [Bool.false_eq_true,if_false,updated]
  refine ⟨EchoReceive.ordinary who rfl (nextRound f h.toFree h.counter),?_⟩
  have ready := EchoReceive.putAt h.toFree (by decide : 7 ≤ 16) (bit (more rounds))
  simp [Machine.engine,Machine.ordinary,Machine.put,Calls.branch,shape.read,Full.branch,
    EchoReceive.copy ready (EchoReceive.bitLive ..) (EchoReceive.bitFree ..),who.views,require,
    bind,Except.bind,must,pure,Except.pure]
  rfl

#print axioms runs
#print axioms Ready.start
#print axioms Ready.after
end Makoto.S1.HostLive.EchoExit
