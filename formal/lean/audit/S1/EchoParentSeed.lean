import EchoParentRound
import Sync

/-! Main queries the scheduler identity only for a bounded service.
    This bridges the concrete Sync.run result to the same integer
    store used by the counter history and the accept guard. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

open EchoReceive (Trace)
variable {fd : Int} {cap : Nat}

structure Before (s : Store) (fd : Int) (cap : Nat) : Prop extends Clean s where
  positive : 0 ≤ fd
  signed : Data.inRange .I64 fd = true
  limit : s.locals[3]? = some (number cap .U64)
  listener : s.locals[5]? = some (number fd .I64)
  avail : available s 26 = true

structure SetupSpans where
  off : Schema.Span
  current : Schema.Span
  value : Schema.Span

def zero : Schema.Rvalue := .Use (.Const (.Int "0" .U64))
def noWake (a : SetupSpans) : Block := [⟨.Let 19 zero,27,a.off⟩]
def currentOp : StmtKind := .Call (some 20) (.Fn 35) [] []
def wake (a : SetupSpans) : Block :=
  [⟨currentOp,28,a.current⟩,⟨.Let 19 (.Use (.Copy 20)),29,a.value⟩]

def tag (cap : Nat) (sch : Sync.Scheduler) : Int := if cap = 0 then 0 else sch.id.val

def Setup (p : Schema.Program) (m : Calls.State) (cap : Nat) (sch : Sync.Scheduler)
    (a : SetupSpans) (s r : Store) (w : Effects.World) (rs : Machine.Tape obs) : Prop :=
  ∃ t, Trace p [(25,.Let 18 (testZero .Eq),({} : Advice)),
      (26,.If (.Copy 18) (noWake a) (wake a),{condition := decide (cap = 0)})]
      (action m s w rs) (action m t w rs) ∧
    if cap = 0 then
      Trace p [(27,.Let 19 zero,({} : Advice))] (action m t w rs) (action m r w rs)
    else
      ∃ u, Sync.run sch .taskCurrent = (sch,.returned (.num .u64 sch.id.val)) ∧
        Full.assign t ⟨20,[]⟩ (number sch.id.val .U64) = some u ∧
        Trace p [(29,.Let 19 (.Use (.Copy 20)),({} : Advice))] (action m u w rs) (action m r w rs)

theorem wakeup (who : Caller p f m) (h : Before s fd cap)
    (sch : Sync.Scheduler) (a : SetupSpans) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ r, Setup p m cap sch a s r w rs ∧ Before r fd cap ∧
      r.locals[19]? = some (number (tag cap sch) .U64) := by
  let t := put s 18 (bit (decide (cap = 0)))
  have h18 : Clean t := h.toClean.write _ (EchoReceive.bitFree ..)
  have cond : compute s (testZero .Eq) = .ok (bit (decide (cap = 0)),s) := by
    simpa using zeroTest h.limit true
  have slot18 : t.locals[18]? = some (bit (decide (cap = 0))) := h.toClean.atSlot (by decide) _
  have kept {r : Store} (clean : Clean r)
      (rest : ∀ i, i ≠ 18 → i ≠ 19 → i ≠ 20 → r.locals[i]? = s.locals[i]?) : Before r fd cap := by
    refine ⟨clean,h.positive,h.signed,(rest 3 (by decide) (by decide) (by decide)).trans h.limit,
      (rest 5 (by decide) (by decide) (by decide)).trans h.listener,?_⟩
    unfold available
    rw [rest 26 (by decide) (by decide) (by decide)]
    exact h.avail
  by_cases off : cap = 0
  · let r := put t 19 (number 0 .U64)
    refine ⟨r,⟨t,.step (bindStep who h.toClean (by decide) cond (bitLive ..))
      (.step (branchStep who slot18 _ _) (.done _)),?_⟩,
      kept (h18.write _ (EchoReceive.numberFree ..)) ?_,?_⟩
    · rw [if_pos off]
      have val : compute t zero = .ok (number 0 .U64,t) := by cbv
      exact .step (bindStep who h18 (by decide) val (numberLive ..)) (.done _)
    · exact fun _ x y _ => (putOther (Ne.symm y)).trans (putOther (Ne.symm x))
    · rw [tag,if_pos off]
      exact h18.atSlot (by decide) _
  · let u := put t 20 (number sch.id.val .U64)
    let r := put u 19 (number sch.id.val .U64)
    have h20 : Clean u := h18.write _ (EchoReceive.numberFree ..)
    have here : u.locals[20]? = some (number sch.id.val .U64) := h18.atSlot (by decide) _
    refine ⟨r,⟨t,.step (bindStep who h.toClean (by decide) cond (bitLive ..))
      (.step (branchStep who slot18 _ _) (.done _)),?_⟩,
      kept (h20.write _ (EchoReceive.numberFree ..)) ?_,?_⟩
    · rw [if_neg off]
      exact ⟨u,rfl,h18.set (by decide) (numberLive ..),
        .step (useStep who h20 (by decide) here (numberLive ..)) (.done _)⟩
    · exact fun _ x y z => (putOther (Ne.symm y)).trans
        ((putOther (Ne.symm z)).trans (putOther (Ne.symm x)))
    · rw [tag,if_neg off]
      exact h20.atSlot (by decide) _

def seedPath : List (Nat × StmtKind × Advice) :=
  [(30,.Let 21 (.Use (.Copy 19)),({} : Advice)),(31,.Let 22 zero,({} : Advice))]

theorem seed (who : Caller p f m) (valid : EchoCounter.Accepted.accepts f = true)
    (h : Before s fd cap) (sch : Sync.Scheduler) (a : SetupSpans)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ r t, Setup p m cap sch a s r w rs ∧ Trace p seedPath (action m r w rs) (action m t w rs) ∧
      EchoCounter.Accepted.History f 0 t ∧ Poll t fd cap (tag cap sch) 0 := by
  obtain ⟨r,start,hr,local19⟩ := wakeup who h sch a w rs
  let u := put r 21 (number (tag cap sch) .U64)
  have h21 : Clean u := hr.toClean.write _ (EchoReceive.numberFree ..)
  have here : u.locals[21]? = some (number (tag cap sch) .U64) := hr.toClean.atSlot (by decide) _
  let t := put u 22 (number 0 .U64)
  have val : compute u zero = .ok (number 0 .U64,u) := by cbv
  have writable := h21.writable 22 (by decide)
  have hist : EchoCounter.Accepted.History f 0 t :=
    .first writable (EchoCounter.Accepted.started valid writable).1
  have kept (i : Nat) (x : i ≠ 21) (y : i ≠ 22) : t.locals[i]? = r.locals[i]? :=
    (putOther (Ne.symm y)).trans (putOther (Ne.symm x))
  refine ⟨r,t,start,.step (useStep who hr.toClean (by decide) local19 (numberLive ..))
    (.step (bindStep who h21 (by decide) val (numberLive ..)) (.done _)),hist,
    h21.write _ (EchoReceive.numberFree ..),hr.positive,hr.signed,
    (kept 3 (by decide) (by decide)).trans hr.limit,(kept 5 (by decide) (by decide)).trans hr.listener,
    (putOther (by decide : 22 ≠ 21)).trans here,h21.atSlot (by decide) _,by decide,?_⟩
  unfold available
  rw [kept 26 (by decide) (by decide)]
  exact hr.avail

#print axioms seed
end Makoto.S1.HostLive.StaticFlow.EchoParent
