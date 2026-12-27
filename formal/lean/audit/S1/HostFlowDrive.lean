import HostFlowState

/-! A checked host activation excludes invalid and stuck driver outcomes.
    Rejections retain the actual reached state, faulting site and ticks.
    The control rank distinguishes exhausted driver fuel from a stop at
    the program step budget. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Advances (p : Schema.Program) (f : Func) (b : Raw.Budget) (obs : Machine.Obs) : Prop :=
  ∀ {c : Raw.Config Window} {m : Calls.State}, Inv p f c m → Full.spent Raw.machine b c = false →
    ∀ (w : Effects.World) (rs : Machine.Tape obs),
      Static.Safe (Full.effectAt Raw.machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack)
        (Ends p f b c)

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {obs : Machine.Obs}
  {c z : Raw.Config Window} {m : Calls.State} {s t : Machine.Memory obs}
  {k n i ticks : Nat} {why : Full.Fault}

theorem remains (advance : Advances p f b obs) (inv : Inv p f c s.calls)
    (path : Full.Live Raw.machine (Machine.engine obs) p f b k c s z t) :
    Inv p f z t.calls ∧ k + Raw.rank b z ≤ Raw.rank b c := by
  induction path with
  | here => exact ⟨inv,by simp⟩
  | @more j source target before after d go _ ih =>
    have next := advance inv (Full.unspent (.inl go.2.2.1)) before.world before.tape
    rw [go.1] at next
    rcases next.2 with ⟨_,_,resume⟩ | ⟨returned,_⟩
    · obtain ⟨reached,bound⟩ := ih resume
      have smaller := Raw.decreases Raw.machine p b d.advice source (by rw [go.2.2.1]; rfl)
      exact ⟨reached,by omega⟩
    · rw [go.2.2.1] at returned
      contradiction

/-- A rejection with fuel remaining must occur before the effect for
    lack of steps, or be the named fault of the effect itself. -/
theorem blames (advance : Advances p f b obs) (inv : Inv p f z t.calls)
    (bad : Full.Fails Raw.machine (Machine.engine obs) p f b z t why) :
    (why = .limit ∧ Full.spent Raw.machine b z = true) ∨
    (Static.Named why ∧ Full.spent Raw.machine b z = false ∧
      Full.effectAt Raw.machine (Machine.engine obs) p f t z.live.stack = .error why) := by
  cases room : Full.spent Raw.machine b z with
  | true => exact .inl ⟨by simpa [Full.Fails,room,Machine.engine] using bad,rfl⟩
  | false =>
    have next := advance inv room t.world t.tape
    cases actual : Full.effectAt Raw.machine (Machine.engine obs) p f t z.live.stack with
    | error e =>
      rw [actual] at next
      simp only [Full.Fails,room,actual,Bool.false_eq_true,if_false] at bad
      subst why
      exact .inr ⟨next,rfl,rfl⟩
    | ok d =>
      rw [actual] at next
      obtain ⟨shape,endAt⟩ := next
      have shape : (Machine.engine obs).shape p f d.data = true := shape
      rcases endAt with ⟨go,none,_⟩ | ⟨done,v,some,ends⟩
      · simp [Full.Fails,room,actual,shape,go,none] at bad
      · have ends : (Machine.engine obs).finish p f d.data v = true := ends
        simp [Full.Fails,room,actual,shape,done,some,ends] at bad

/-- A complete witness for the reason for a rejection, including the
    actual control and memory at the stop. -/
def Reason (p : Schema.Program) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Raw.Config Window) (s : Machine.Memory obs) (why : Full.Fault) (i ticks : Nat) : Prop :=
  ∃ k z t, Full.Live Raw.machine (Machine.engine obs) p f b k c s z t ∧
    Inv p f z t.calls ∧ k + Raw.rank b z ≤ Raw.rank b c ∧ i = Full.place Raw.machine z.live.stack ∧
    ((k = n ∧ why = .limit ∧ ticks = z.ticks) ∨
     (k < n ∧ ticks = z.ticks + 1 ∧
       ((why = .limit ∧ Full.spent Raw.machine b z = true) ∨
        (Static.Named why ∧ Full.spent Raw.machine b z = false ∧
          Full.effectAt Raw.machine (Machine.engine obs) p f t z.live.stack = .error why))))

theorem rejection (advance : Advances p f b obs) (inv : Inv p f c m)
    (w : Effects.World) (rs : Machine.Tape obs)
    (bad : Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ = .rejected why i ticks) :
    Reason p f b n c ⟨m,w,rs⟩ why i ticks := by
  obtain ⟨k,z,t,le,path,pos,stop⟩ := Full.locateFailure bad
  obtain ⟨reached,bound⟩ := remains advance inv path
  refine ⟨k,z,t,path,reached,bound,pos,?_⟩
  rcases stop with ⟨none,limit,count⟩ | ⟨some,count,fault⟩
  · exact .inl ⟨by omega,limit,count⟩
  · exact .inr ⟨by omega,count,blames advance reached fault⟩

theorem Reason.cause (reason : Reason p f b n c s why i ticks) :
    Static.Named why ∨ why = .limit := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := reason
  rcases stop with ⟨_,limit,_⟩ | ⟨_,_,⟨limit,_⟩ | ⟨fault,_⟩⟩
  · exact .inr limit
  · exact .inr limit
  · exact .inl fault

theorem neverInvalid (advance : Advances p f b obs) (inv : Inv p f c m)
    (w : Effects.World) (rs : Machine.Tape obs)
    (bad : Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ = .rejected why i ticks) :
    why ≠ .invalid ∧ why ≠ .trapped := by
  rcases (rejection advance inv w rs bad).cause with named | rfl
  · exact ⟨named.1,named.2.1⟩
  · simp

/-- Above the initial control rank, a limit identifies exactly the
    reached instruction or loop entry that exhausted the step budget. -/
theorem rankBound (advance : Advances p f b obs) (inv : Inv p f c m)
    (w : Effects.World) (rs : Machine.Tape obs) (enough : Raw.rank b c < n)
    (bad : Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ = .rejected .limit i ticks) :
    ∃ k z t, Full.Live Raw.machine (Machine.engine obs) p f b k c ⟨m,w,rs⟩ z t ∧
      Inv p f z t.calls ∧ k < n ∧ Full.spent Raw.machine b z = true ∧
      i = Full.place Raw.machine z.live.stack ∧ ticks = z.ticks + 1 := by
  obtain ⟨k,z,t,path,reached,bound,pos,stop⟩ := rejection advance inv w rs bad
  rcases stop with ⟨exhausted,_⟩ | ⟨room,count,⟨_,spent⟩ | ⟨impossible,_⟩⟩
  · omega
  · exact ⟨k,z,t,path,reached,room,spent,pos,count⟩
  · exact (impossible.2.2 rfl).elim

/-- For any fuel and any reply tape. Initial ownership uniqueness is
    needed only for the additional history and conservation guarantee
    on a successful execution. -/
theorem outcome (advance : Advances p f b obs) (inv : Inv p f c m)
    (w : Effects.World) (rs : Machine.Tape obs) (n : Nat) :
    (∃ out, Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ = .success out ∧
      ((Calls.engine.books m).Nodup →
        Full.Correct Raw.machine (Machine.engine obs) p f b c ⟨m,w,rs⟩ out)) ∨
    ∃ why i ticks, Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ = .rejected why i ticks ∧
      why ∈ [Full.Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] ∧
      Reason p f b n c ⟨m,w,rs⟩ why i ticks := by
  cases run : Full.drive Raw.machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩ with
  | success out => exact .inl ⟨out,rfl,fun distinct => Machine.correct distinct run⟩
  | rejected err site count =>
    have reason := rejection advance inv w rs run
    refine .inr ⟨err,site,count,rfl,?_,reason⟩
    rcases reason.cause with fault | rfl
    · exact List.mem_append_left [.limit] (Static.named.mp fault)
    · simp

#print axioms remains
#print axioms blames
#print axioms rejection
#print axioms neverInvalid
#print axioms rankBound
#print axioms outcome
end Makoto.S1.HostLive.StaticFlow
