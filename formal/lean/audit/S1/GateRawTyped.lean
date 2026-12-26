import GateRawTypedBranch

/-! The finite-prefix correspondence with Calls.shape checked across
    both activations after every instruction and control transition. -/
namespace Makoto.S1.GateRaw.Typed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store}
  {obs : Obs} {rs : Replies} {a : Host.State}

private theorem pay (w : World) (n : Nat) :
    GateLive.charge (Host.charge .random w) n = GateLive.charge w (n+1) := by
  simp [GateLive.charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind,List.replicate_succ]

theorem simulate (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s)
    (allowed : GateLoop.admitted obs GateLive.inputs a rs) (n : Nat) (w : World) :
    let res := GateLoop.run GateLive.inputs a rs
    (GateLive.unused res).length ≤ rs.length ∧
    ∃ t m, LoopStore t (GateLive.state res) ∧ Finished p t res ∧
      Walk p f obs (atMain (atCall sp) n s w rs)
        (atMain (endStack sp res) m t (GateLive.charge w (rs.length - (GateLive.unused res).length))
          (GateLive.unused res)) (answer res) := by
  induction rs generalizing n w a s with
  | nil =>
    refine ⟨Nat.le_refl 0,s,n,ok,fun _ bad => by contradiction,?_⟩
    simp only [GateLoop.run,GateLive.unused,GateLive.charge,List.length_nil,Nat.sub_zero,
      List.replicate_zero,List.append_nil]
    exact .idle _ (frameShape h typed)
  | cons r rs ih =>
    let u := Host.charge .random w
    obtain ⟨allowed,more⟩ := allowed
    obtain ⟨live,tt,status,call⟩ := host (n := n) (w := w) (rs := rs) h ok typed allowed
    obtain ⟨v,k,hv,tv,decision,test⟩ := guardPath (obs := obs) (n := n+1) (tail := inLoop sp)
      (w := u) (rs := rs) h live tt status
    have throughGuard := call.thenDo test
    dsimp only
    rw [GateLoop.run]
    cases branch : GateLoop.accepts (GateLoop.advance GateLive.inputs a r) with
    | false =>
      rw [if_neg (by decide)]
      rw [branch] at decision
      have next := throughGuard.thenDo (again h tv decision)
      obtain ⟨len,t,m,ht,finished,path⟩ := ih hv tv (more branch) (k+2) u
      refine ⟨Nat.le_succ_of_le len,t,m,ht,finished,?_⟩
      unfold u at path
      rw [pay] at path
      rw [List.length_cons,Nat.succ_sub len]
      exact next.thenDo path
    | true =>
      rw [if_pos rfl]
      rw [branch] at decision
      have exit := throughGuard.thenDo (breakLoop h tv decision)
      obtain ⟨t,ht,_,path⟩ := finishPath (obs := obs) (n := k+2) (w := u) (rs := rs) h hv tv
      refine ⟨Nat.le_succ _,t,k+2+3,ht,?_,?_⟩
      · intro val same
        cases same
        exact ht.finish h.toShape
      · simp only [GateLive.unused,List.length_cons,Nat.add_sub_cancel_left]
        exact exit.thenDo path

/-- The initial call activation and every intermediate result satisfy
    Calls.shape. The same typed trace supplies all choices for both the
    source and window continuations. -/
theorem draw (h : Decl p f g sp gp)
    (allowed : GateLoop.admitted obs GateLive.inputs GateLoop.initial rs) (w : World) :
    let res := GateLoop.run GateLive.inputs GateLoop.initial rs
    GateLoop.Progress obs GateLive.inputs GateLoop.initial rs res ∧
    Calls.shape p (frame initial) = true ∧
    ∃ t m, LoopStore t (GateLive.state res) ∧ t.inventory = [] ∧ Finished p t res ∧
      Walk p f obs ⟨entry sp,frame initial,w,rs⟩
        (atMain (endStack sp res) m t (GateLive.charge w (rs.length - (GateLive.unused res).length))
          (GateLive.unused res)) (answer res) ∧ Replays p sp m res := by
  obtain ⟨_,t,m,live,finish,path⟩ := simulate h started h.first allowed 3 w
  have all := (start h).thenDo path
  refine ⟨GateLoop.draw allowed,frameShape h h.initial,t,m,live,live.toGood.inventory,finish,all,?_⟩
  obtain ⟨as,bound,steps⟩ := all.path.replay
  have startEq := (begins h.toShape bound).1
  rw [← Raw.initial Raw.machine] at startEq
  obtain ⟨c,init,erase⟩ := Option.map_eq_some_iff.mp startEq
  refine ⟨c,as,bound,init,erase,fun n room => ⟨steps n room,?_⟩⟩
  rw [Raw.projects,erase]
  exact steps n room

end Makoto.S1.GateRaw.Typed
