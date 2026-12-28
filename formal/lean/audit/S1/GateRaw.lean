import GateRawControl

/-! Finite prefixes of the released draw loop, including non-host data
    operations and the ordinary continuation stack. No fairness or eventual
    success of the random provider is assumed. This is a trace theorem,
    not a change to the general Calls.engine driver or its admissibility
    checks. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def endStack (sp : Spans) : GateLoop.Outcome → Stack
  | .waiting _ => atCall sp
  | .returned .. => doneStack

def answer : GateLoop.Outcome → Answer
  | .waiting _ => none
  | .returned x _ _ => some (number x .U8)

def Finished (p : Schema.Program) (t : Store) (res : GateLoop.Outcome) : Prop :=
  ∀ v, answer res = some v → Calls.finish p (frame t) v = true

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store} {obs : Obs}
  {w : World} {rs : Replies} {n : Nat} {a : Host.State}

private theorem pay (w : World) (n : Nat) :
    GateLive.charge (Host.charge .random w) n = GateLive.charge w (n+1) := by
  simp [GateLive.charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind,List.replicate_succ]

theorem simulate (h : Shape p f g sp gp) (ok : LoopStore s a)
    (allowed : GateLoop.admitted obs GateLive.inputs a rs) (n : Nat) (w : World) :
    let res := GateLoop.run GateLive.inputs a rs
    (GateLive.unused res).length ≤ rs.length ∧
    ∃ t m, LoopStore t (GateLive.state res) ∧ Finished p t res ∧
      Path p f obs (atMain (atCall sp) n s w rs)
        (atMain (endStack sp res) m t (GateLive.charge w (rs.length - (GateLive.unused res).length))
          (GateLive.unused res)) (answer res) := by
  induction rs generalizing n w a s with
  | nil =>
    refine ⟨Nat.le_refl 0,s,n,ok,fun _ bad => by contradiction,?_⟩
    simp only [GateLoop.run,GateLive.unused,GateLive.charge,List.length_nil,Nat.sub_zero,
      List.replicate_zero,List.append_nil]
    exact .idle _
  | cons r rs ih =>
    let b := GateLoop.advance GateLive.inputs a r
    let u := Host.charge .random w
    obtain ⟨admit,more⟩ := allowed
    obtain ⟨live,status,call⟩ := host (n := n) (w := w) (rs := rs) h ok admit
    obtain ⟨v,k,hv,decision,test⟩ := guardPath (obs := obs) (n := n+1) (tail := inLoop sp)
      (w := u) (rs := rs) h live status
    have prefix' := call.thenDo test
    dsimp only
    rw [GateLoop.run]
    cases branch : GateLoop.accepts (GateLoop.advance GateLive.inputs a r) with
    | false =>
      rw [if_neg (by decide)]
      rw [branch] at decision
      have next := prefix'.thenDo (again h decision)
      obtain ⟨len,t,m,ht,finished,path⟩ := ih hv (more branch) (k+2) u
      refine ⟨Nat.le_succ_of_le len,t,m,ht,finished,?_⟩
      unfold u at path
      rw [pay] at path
      rw [List.length_cons,Nat.succ_sub len]
      exact next.thenDo path
    | true =>
      rw [if_pos rfl]
      rw [branch] at decision
      have exit := prefix'.thenDo (breakLoop h decision)
      obtain ⟨t,ht,path⟩ := finishPath (obs := obs) (n := k+2) (w := u) (rs := rs) h hv
      refine ⟨Nat.le_succ _,t,k+2+3,ht,?_,?_⟩
      · intro val same
        cases same
        exact ht.finish h
      · simp only [GateLive.unused,List.length_cons,Nat.add_sub_cancel_left]
        exact exit.thenDo path

def entry (sp : Spans) : Cursor := control [.block (drawCode sp)] 0

/-- The same choices also replay with the window cursor, after projecting
    its program counters to the remaining source blocks. -/
def Replays (p : Schema.Program) (sp : Spans) (m : Nat) (res : GateLoop.Outcome) : Prop :=
  ∃ (c : Raw.Config Raw.Window) (choices : List Raw.Advice) (bound : Nat),
    Raw.beginAt Raw.machine p 5 = some c ∧ Raw.erase Raw.machine c = entry sp ∧
    ∀ n, bound ≤ n →
      Raw.run Raw.source p ⟨n,2⟩ (entry sp) choices =
        (status (answer res),control (endStack sp res) m) ∧
      Raw.finalView Raw.machine (Raw.run Raw.machine p ⟨n,2⟩ c choices) =
        (status (answer res),control (endStack sp res) m)

theorem begins (h : Shape p f g sp gp) (bound : Nat) :
    Raw.beginAt Raw.source p 5 = some (entry sp) ∧
    Calls.prepare p f [] = some initial ∧ Calls.boot f 5 initial ⟨bound,2⟩ = frame initial := by
  refine ⟨?_,h.start,?_⟩
  · simp only [Raw.beginAt,h.main,h.draw,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.args]
    rfl

/-- The path starts at the decoded function entry. Its only special
    transition is a checked host call. A returned byte passes Calls.finish.
    Otherwise the cursor is immediately before another host call. -/
theorem draw (h : Shape p f g sp gp)
    (allowed : GateLoop.admitted obs GateLive.inputs GateLoop.initial rs) (w : World) :
    let res := GateLoop.run GateLive.inputs GateLoop.initial rs
    GateLoop.Progress obs GateLive.inputs GateLoop.initial rs res ∧
    ∃ t m, LoopStore t (GateLive.state res) ∧ t.inventory = [] ∧ Finished p t res ∧
      Path p f obs ⟨entry sp,frame initial,w,rs⟩
        (atMain (endStack sp res) m t (GateLive.charge w (rs.length - (GateLive.unused res).length))
          (GateLive.unused res)) (answer res) ∧ Replays p sp m res := by
  obtain ⟨_,t,m,live,finish,path⟩ := simulate h started allowed 3 w
  have all := (start h).thenDo path
  refine ⟨GateLoop.draw allowed,t,m,live,live.toGood.inventory,finish,all,?_⟩
  obtain ⟨as,bound,steps⟩ := all.replay
  have startEq := (begins h bound).1
  rw [← Raw.initial Raw.machine] at startEq
  obtain ⟨c,init,erase⟩ := Option.map_eq_some_iff.mp startEq
  refine ⟨c,as,bound,init,erase,fun n room => ⟨steps n room,?_⟩⟩
  rw [Raw.projects,erase]
  exact steps n room

theorem zeros (h : Shape p f g sp gp) (obs : Obs) (w : World) (n : Nat) :
    ∃ t m, LoopStore t GateLoop.initial ∧
      Path p f obs ⟨entry sp,frame initial,w,List.replicate n GateLoop.zeroReply⟩
        (atMain (atCall sp) m t (GateLive.charge w n) []) none ∧
      Replays p sp m (.waiting GateLoop.initial) := by
  obtain ⟨allowed,wait⟩ := GateLoop.zeros obs GateLive.inputs n
  obtain ⟨_,t,m,ok,_,_,path,replay⟩ := draw h allowed w
  rw [wait] at ok path replay
  simp only [GateLive.unused,List.length_nil,Nat.sub_zero,List.length_replicate] at path
  exact ⟨t,m,ok,path,replay⟩

end Makoto.S1.GateRaw
