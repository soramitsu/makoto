import GateFixedPath

/-! A finite prefix sampled from the original oracle and ending at the
    first accepted byte is sufficient for driver progress on that oracle.
    Error replies are allowed to change the buffer before a retry. -/
namespace Makoto.S1.GateRaw.Entry.Fixed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {obs : Obs}
  {tape : Machine.Tape obs} {rs : Replies} {s : Store} {a last : Host.State} {x : Int}

def drop (tape : Machine.Tape obs) (n : Nat) : Machine.Tape obs := fun i => tape (i+n)

private theorem retryTail (tape : Machine.Tape obs) (n : Nat) :
    drop (Machine.tail tape) n = drop tape (n+1) := by
  funext i
  simp [drop,Machine.tail,Nat.add_assoc]

private theorem retryWorld (w : World) (n : Nat) :
    GateLive.charge (Host.charge .random w) n = GateLive.charge w (n+1) := by
  simp [GateLive.charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind,List.replicate_succ]

theorem loop (h : Typed.Decl p f g sp gp) (hosts : Drive.bodyless p = true)
    (live : LoopStore s a) (ty : Typed.Typed p f s)
    (atSites : samples a tape rs) (done : GateLoop.run GateLive.inputs a rs = .returned x last [])
    (n : Nat) (w : World) :
    ∃ t k, LoopStore t last ∧ Segment p f (atMain (atCall sp) n s w []) tape
      (atMain doneStack k t (GateLive.charge w rs.length) []) (drop tape rs.length)
      (some (number x .U8)) := by
  induction rs generalizing n w tape s a with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨rfl,path⟩ := atSites
    let u := Host.charge .random w
    obtain ⟨next,typed,status,call⟩ := request h live ty n w tape
    obtain ⟨v,k,hv,tv,decision,test⟩ := Typed.guardPath (obs := obs) (n := n+1)
      (tail := inLoop sp) (w := u) (rs := []) h next typed status
    have first := call.thenDo (unchanged h hosts test rfl (Machine.tail tape))
    rw [GateLoop.run,← change] at done
    cases branch : GateLoop.accepts (change a (current a tape)) with
    | false =>
      rw [if_neg (Bool.eq_false_iff.mp branch)] at done
      rw [branch] at decision
      have again := Typed.again (obs := obs) (w := u) (rs := []) (n := k) h tv decision
      obtain ⟨t,j,ok,more⟩ := ih hv tv path done (k+2) u
      unfold u at more
      rw [retryTail,retryWorld] at more
      exact ⟨t,j,ok,first.thenDo ((unchanged h hosts again rfl _).thenDo more)⟩
    | true =>
      rw [if_pos branch] at done
      cases done
      rw [branch] at decision
      obtain ⟨t,ok,_,finish⟩ := Typed.finishPath (obs := obs) (n := k+2) (w := u) (rs := []) h hv tv
      have exit := (Typed.breakLoop (n := k) h tv decision).thenDo finish
      exact ⟨t,k+2+3,ok,first.thenDo (unchanged h hosts exit rfl _)⟩

/-- The original tape is fixed before the budgets are chosen. A single
    bound suffices for every larger draw step and fuel allowance. -/
theorem source (h : Typed.Decl p f g sp gp) (hosts : Drive.bodyless p = true)
    (atSites : samples GateLoop.initial tape rs)
    (done : GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last []) (w : World) :
    1 ≤ x ∧ x ≤ 255 ∧ ∃ (t : Store) (ticks : Nat) (ds : Drive.Events obs) (bound : Nat),
      LoopStore t last ∧ ∀ steps fuel, bound ≤ steps →
        let final : Machine.Memory obs := ⟨frame t,GateLive.charge w rs.length,drop tape rs.length⟩
        drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ (ds.length+fuel)
          (entry sp) ⟨frame initial,w,tape⟩ =
          .success ⟨control doneStack ticks,final,number x .U8,ds.map (·.advice),ds.map (·.data)⟩ := by
  have progress := GateLoop.draw atSites.valid
  rw [done] at progress
  have same : x = GateLoop.byte last.buf := by
    suffices ∀ (a : Host.State) (us : Replies),
        GateLoop.run GateLive.inputs a us = .returned x last [] → x = GateLoop.byte last.buf from
      this _ _ done
    intro a us
    induction us generalizing a with
    | nil => intro bad; contradiction
    | cons r rest ih =>
      rw [GateLoop.run]
      split
      · intro eq; cases eq; rfl
      · exact ih _
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lo,hi⟩ := progress
  obtain ⟨t,k,ok,body⟩ := loop h hosts started h.first atSites done 3 w
  have start := Typed.start (obs := obs) (w := w) (rs := []) h
  obtain ⟨ds,bound,ran⟩ := (unchanged h hosts start rfl tape).thenDo body
  refine ⟨lo,hi,t,k,ds,bound,ok,fun steps fuel room => ?_⟩
  have did := ran steps fuel room (fun z eq => by cases eq; rw [same]; exact ok.finish h.toShape)
  rw [Drive.continuation,Drive.pushed] at did
  exact did

#print axioms source
end Makoto.S1.GateRaw.Entry.Fixed
