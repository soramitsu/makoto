import HostCellAfterStep

/-! Execute the checked count path with the caller's actual
    continuations. On a short write break out of the inner loop.
    On a full write leave the worker at its shift call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {x : Route} {input m out : Mem} {stops : Bool}

theorem atBranch {loc : Span}
    (site : x.inner.body[14]? =
      some ⟨.If (.Copy 31) (failure x.j x.l) [],41,loc⟩)
    (ticks : x.clock + 5 ≤ 64) (same : Stable input m)
    (branch : EchoReceive.Trace p
      ((41,.If (.Copy 31) (failure x.j x.l) [],({condition := stops} : Raw.Advice)) ::
        (if stops then (failure x.j x.l).map fun stmt => (stmt.site,stmt.kind,({} : Raw.Advice)) else []))
      m out) :
    Path p f x stops input out ((if stops then 2 else 1)+1) (x.here 5) m := by
  cases branch with | step choose rest =>
  cases stops
  · cases rest
    exact advance (i := 5) (t := Complete.arm (x.finish false)) site (by decide) ticks same choose rfl
      ⟨rfl,rfl⟩ (fun room => pop room p f _ _)
  · cases rest with | step set last =>
    cases last with | step leave done =>
    cases done
    have pass := quiet rfl (by simp [Calls.touched,Calls.moved]) same choose
    have tail := quiet rfl (by simp [Calls.touched,Calls.moved]) pass set
    refine advance (i := 5) (t := x.here 6) site (by decide) ticks same choose rfl ⟨rfl,rfl⟩ ?_
    intro t6
    refine advance (i := 6) (t := x.here 7) (loc := x.j) rfl (by decide) t6 pass set rfl ⟨rfl,rfl⟩ ?_
    intro t7
    exact advance (i := 7) (t := x.finish true) (loc := x.l) rfl (by decide) t7 tail leave rfl
      ⟨rfl,rfl⟩ (fun endAt => .inr ⟨endAt,rfl⟩)

theorem control (src : Source x.inner x.j x.l) (clock : x.clock ≤ 64)
    (ops : EchoReceive.Trace p (countPath x.j x.l stops) input out) (f : Func) :
    Path p f x stops input out (turns stops) (x.here 0) input := by
  obtain ⟨_,q0⟩ := fetched (i := 0) (k := .Let 28 (.Use (.Copy 27))) (site := 36) src rfl
  obtain ⟨_,q1⟩ := fetched (i := 1) (k := .Let 29 (.Cast (.Copy 28) .U64 false)) (site := 37) src rfl
  obtain ⟨_,q2⟩ := fetched (i := 2) (k := .Let 30 addition) (site := 38) src rfl
  obtain ⟨_,q3⟩ := fetched (i := 3) (k := .Assign ⟨17,[]⟩ (.Copy 30)) (site := 39) src rfl
  obtain ⟨_,q4⟩ := fetched (i := 4) (k := .Let 31 short) (site := 40) src rfl
  obtain ⟨_,q5⟩ := fetched (i := 5) (k := .If (.Copy 31) (failure x.j x.l) []) (site := 41) src rfl
  simp only [countPath,countOps,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at ops
  cases ops with | step copy next =>
  cases next with | step cast next =>
  cases next with | step add next =>
  cases next with | step put next =>
  cases next with | step test branch =>
  have begin : Stable input input := ⟨input.calls.live.store,rfl,rfl,rfl⟩
  have s1 := quiet rfl (by decide) begin copy
  have s2 := quiet rfl (by decide) s1 cast
  have s3 := quiet rfl (by decide) s2 add
  have s4 := quiet rfl (by decide) s3 put
  have s5 := quiet rfl (by decide) s4 test
  unfold turns
  refine advance (i := 0) (t := x.here 1) q0 (by cases stops <;> decide)
    clock begin copy rfl ⟨rfl,rfl⟩ ?_
  intro t1
  refine advance (i := 1) (t := x.here 2) q1 (by cases stops <;> decide)
    t1 s1 cast rfl ⟨rfl,rfl⟩ ?_
  intro t2
  refine advance (i := 2) (t := x.here 3) q2 (by cases stops <;> decide)
    t2 s2 add rfl ⟨rfl,rfl⟩ ?_
  intro t3
  refine advance (i := 3) (t := x.here 4) q3 (by cases stops <;> decide)
    t3 s3 put rfl ⟨rfl,rfl⟩ ?_
  intro t4
  exact advance (i := 4) (t := x.here 5) q4 (by cases stops <;> decide)
    t4 s4 test rfl ⟨rfl,rfl⟩ (fun t5 => atBranch q5 t5 s5 branch)

#print axioms atBranch
#print axioms control
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
