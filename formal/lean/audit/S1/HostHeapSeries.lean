import HostHeapCallWhole

/-! Straight-line box operations and calls to allocating helpers.
    Each checked edge has its own exact cost and consumes one answer.
    The continuation may have any length and any allocation stream. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x next : Window}
  {op : StmtKind} {site : Nat} {loc : Span} {st u : Static.St} {cost : Nat}

def edge (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind) : Option (Static.St × Nat) :=
  match check p f st op with
  | some z => some (z,3)
  | none => do
    let (l,i,o) ← BoxOracle.select op
    guard (Calls.gentle f op = true)
    let z ← BoxOracle.check p f st l i o
    return (z,1)

def finish (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Option Nat
  | .Return arg => do
    guard (Calls.gentle f (.Return arg) = true)
    let _ ← StaticFlow.action p f (fun _ => false) (.Return arg) st
    return 1
  | _ => none

def scan (p : Schema.Program) (f : Func) (st : Static.St) : Block → Option Nat
  | [] => none
  | stmt :: rest =>
    if rest.isEmpty then finish p f st stmt.kind else do
      let (u,n) ← edge p f st stmt.kind
      return n + (← scan p f u rest)

theorem edgeCases (ok : edge p f st op = some (u,cost)) :
    (check p f st op = some u ∧ cost = 3) ∨
      ∃ l i o, op = call l i o ∧ Calls.gentle f op = true ∧
        BoxOracle.check p f st l i o = some u ∧ cost = 1 := by
  unfold edge at ok
  split at ok
  · cases ok
    exact .inl ⟨by assumption,rfl⟩
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨l,i,o,selected,_,quiet,z,done,rfl,rfl⟩ := ok
  unfold BoxOracle.select at selected
  split at selected <;> try contradiction
  cases selected
  exact .inr ⟨_,_,_,rfl,quiet,done,rfl⟩

theorem costs {code : Block} (ok : scan p f st code = some cost) : code.length ≤ cost := by
  induction code generalizing st cost with
  | nil => exact Nat.zero_le _
  | cons stmt rest ih =>
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      rw [empty]
      unfold finish at ok
      split at ok <;> try contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      exact Nat.le_refl _
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,k,step,n,next,rfl⟩ := ok
      have bound := ih next
      rw [List.length_cons]
      rcases edgeCases step with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> omega

abbrev AnswerAt (obs : Obs) := Answer Window (Memory obs) Full.Value

theorem continueAt
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (standing : Calls.Stands p f s.host.calls.live)
    (synced : Calls.Synced b c s.host.calls) (stock : 0 < s.stock.length)
    (top : c.live.stack = [.block x])
    (found : machine.fetch x = some (⟨op,site,loc⟩,next))
    (ok : edge p f st op = some (u,cost))
    (time : c.ticks+cost ≤ b.steps) (depth : cost = 3 → c.saved.length+1 < b.depth)
    (oracle : Oracle) (n : Nat) :
    ∃ t out, t.next = s.next+1 ∧ s.stock.length ≤ t.stock.length+1 ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (returned s t out).host.calls ∧
      ∀ result : AnswerAt obs, drive machine (HostReserve.engine obs oracle) p f b n
        (Stack.resume c next [] cost) (returned s t out) = .success result →
      ∃ hist choices, hist.length = cost ∧
        drive machine (HostReserve.engine obs oracle) p f b (cost+n) c s =
          .success {result with history := hist ++ result.history,choices := choices ++ result.choices} := by
  rcases edgeCases ok with ⟨helper,rfl⟩ | ⟨l,i,o,rfl,quiet,alloc,rfl⟩
  · obtain ⟨child,up,t,out,_,_,run,answer,fixed,frame⟩ :=
      driveCall live closed standing synced stock top found helper time (depth rfl) oracle f n
    refine ⟨t,out,answer.1,BoxOracle.enough answer,fixed,frame,?_⟩
    intro result rest
    refine ⟨[entered s child up,commit (entered s child up) t,returned s t out],[{},{},{}],rfl,?_⟩
    rw [Nat.add_comm 3,run,rest]
    rfl
  obtain ⟨a,ids,names⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
  obtain ⟨t,run,frame,fixed,answer⟩ := progress closed live names alloc quiet oracle
  have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
    rw [Static.fetched' top found time rfl,nextOp alloc]
    rfl
  refine ⟨t,t.store,answer.1,BoxOracle.enough answer,fixed,frame,?_⟩
  intro result rest
  refine ⟨[commit s t],[{}],rfl,?_⟩
  change drive machine _ _ _ _ _ _ (commit s t) = _ at rest
  rw [Nat.add_comm 1,Stack.proceed top found time run frame.shape event,rest]
  rfl

end Makoto.S1.HostReserve.StaticBox.Series
