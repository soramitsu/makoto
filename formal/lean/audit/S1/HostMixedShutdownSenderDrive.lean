import HostMixedShutdownSenderTrail

/-! Lift a verified standalone sender above the actual caller.
    The worker clock is independent of the specification clock.
    The nested call executes on the original tape, including every
    write attempt, and returns the report to the worker's place. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
variable {base : StaticFlow.Origin} {n : Nat} {out : Nested.Answer}

def Safe (p : Schema.Program) (g : Func) (worker : Raw.Budget) (x : Nested.Stack) :=
  ∀ (c : Config) (m : Mem), c.live.fid = 5 → c.live.unlock = false → m.calls.live.fid = 5 →
    Calls.shape p m.calls = true →
    alignedService p g worker (Nested.embed x c) (Nested.memory x m) = true

theorem continued {d : Nested.Change}
    (inv : Inv (fun _ => false) base p b c m.calls)
    (go : Go Raw.machine eng p sender b c m d)
    (same : Nested.Kept m d) (alone : m.calls.saved = []) :
    Inv (fun _ => false) base p b (Raw.step Raw.machine p b d.advice c).state d.data.calls ∧
      (Raw.step Raw.machine p b d.advice c).state.saved = c.saved := by
  have closed : ClosedCalls p (fun _ => false) := by intro _ no;contradiction
  have next := StaticFlow.advance (f := sender) closed inv (unspent (.inl go.2.2.1)) m.world m.tape
  rw [show (⟨m.calls,m.world,m.tape⟩ : Mem) = m from rfl,go.1] at next
  rcases next.2 with ⟨_,_,after⟩ | ⟨ret,_⟩
  · refine ⟨after,?_⟩
    obtain ⟨_,before⟩ := inv
    obtain ⟨_,after⟩ := after
    have old := before.synced.1
    have fresh := after.synced.1
    rw [same.1,alone] at fresh
    rw [alone] at old
    exact (List.length_eq_zero_iff.mp fresh).trans (List.length_eq_zero_iff.mp old).symm
  rw [go.2.2.1] at ret
  contradiction

theorem simulate [Meaning] (safe : Safe p g worker x)
    (inv : Inv (fun _ => false) base p b c m.calls)
    (alone : m.calls.saved = []) (actor : c.live.fid = 5) (id : m.calls.live.fid = 5)
    (start : Calls.shape p m.calls = true)
    (ran : drive Raw.machine (HostLive.Machine.engine emptyObs) p sender b n c m = .success out)
    (resume : out.memory.calls.input = m.calls.input → Nested.Resumes p x out v) :
    Result p g worker x (Nested.embed x c) (Nested.memory x m) v := by
  induction n generalizing c m out with
  | zero => contradiction
  | succ n ih =>
    have free : c.live.unlock = false := by obtain ⟨_,h⟩ := inv;exact h.synced.2.2.1
    have here := safe c m actor free id start
    cases room : spent Raw.machine worker (Nested.embed x c) with
    | true => exact ⟨_,_,.here _ _,.inl ⟨room,actor,rfl⟩⟩
    | false =>
      rw [drive] at ran
      dsimp only at ran
      split at ran <;> try contradiction
      rename_i old
      have paid := Bool.eq_false_iff.mpr old
      split at ran <;> try contradiction
      rename_i d did
      obtain ⟨kept,actual,last⟩ := Nested.effect (x := x) inv alone did
      split at ran <;> try contradiction
      rename_i shape
      split at ran <;> try contradiction
      · rename_i go empty
        cases rest : drive Raw.machine (HostLive.Machine.engine emptyObs) p sender b n
            (Raw.step Raw.machine p b d.advice c).state d.data with
        | rejected => rw [rest] at ran;contradiction
        | success z =>
          rw [rest] at ran
          cases ran
          have step : Go Raw.machine eng p sender b c m d := ⟨did,shape,go,empty⟩
          obtain ⟨next,same⟩ := continued inv step kept alone
          obtain ⟨running,eq,fid⟩ := Scan.Nested.Lift.advance x.offset paid room go same
          change (Raw.step Raw.machine p worker d.advice (Nested.embed x c)).status = .running at running
          change (Raw.step Raw.machine p worker d.advice (Nested.embed x c)).state =
            Nested.embed x (Raw.step Raw.machine p b d.advice c).state at eq
          obtain ⟨z,t,path,good⟩ := ih next (kept.1.trans alone) (fid.trans actor)
            (kept.2.1.trans id) shape rest (fun same => resume (same.trans kept.2.2.2))
          rw [Nested.adjusted,empty] at actual
          exact ⟨z,t,.next here actor room actual running eq path,good⟩
      · rename_i answer ended value
        split at ran <;> try contradiction
        cases ran
        obtain ⟨⟨_,_,_,_,_,top,found,kind⟩,_⟩ := last answer value
        rw [Nested.adjusted,value] at actual
        have landed := Scan.Nested.Lift.returning (p := p) x.offset top found kind room free
        refine ⟨⟨x.caller,x.below,c.ticks+x.offset+1⟩,v,
          .next here actor room (actual.trans (resume kept.2.2.2)) ?_ ?_ (.here _ _),
          .inr ⟨rfl,rfl,?_,rfl⟩⟩
        · exact congrArg Raw.Event.status landed
        · exact congrArg Raw.Event.state landed
        change x.offset < c.ticks + x.offset + 1
        omega

#print axioms continued
#print axioms simulate
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
