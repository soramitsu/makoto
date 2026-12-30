import HostTypedStatsExec

/-! Replay the exclusive call, both returns, and the shallow-depth
    case. No assumption that the input counters are already ordered
    is needed to prove the returned pair is valid. -/
namespace Makoto.S1.EchoLock.Record.RequestRun
open Schema Raw Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {s t : Store}
  {r x y : Int} {v : V} {b : Raw.Budget} {n ticks room : Nat}
  {obs : Machine.Obs} {a : HostBox.Request obs} {stock : List Nat}
  {c d : C} {u w : State} {adv : Raw.Advice}
  {up : Raw.Frame Raw.Block} {k : K} {caller : Calls.Act}

variable {z : Int}

theorem terminal (h : Shape p f g fp gp) :
    Returns a stock p f ⟨ready fp,[],ticks⟩ (outer v x y a.budget) v := by
  let u := outer v x y a.budget
  have result : Calls.perform p u (.Return none) =
      .ok {data := u,result := some Full.unit} := by
    simp only [u,Calls.perform,outer,frame,h.root,must,bind,Except.bind]
    rfl
  let c : C := ⟨ready fp,[],ticks⟩
  have eff : effectAt source (HostReserve.engine obs a.oracle) p f (wrap a stock u) c.live.stack =
      .ok {data := wrap a stock u,result := some Full.unit} :=
    lift (stmt := ⟨.Return none,1,fp 1⟩) f ⟨rfl,rfl,rfl,rfl⟩ result
  change Returns a stock p f c u v
  intro fuel out run
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [drive] at run
    dsimp only at run
    split at run <;> try contradiction
    simp only [eff] at run
    split at run <;> try contradiction
    cases status : (Raw.step source p a.budget {} c).status <;>
      simp only [status] at run <;> try contradiction
    split at run <;> try contradiction
    cases run
    exact ⟨rfl,rfl⟩

theorem returned (h : Shape p f g fp gp) (depth : 2 ≤ a.budget.depth)
    (ok : Good p g t) (root : t.locals[0]? = some v) (valid : StatsRefinement.Valid p 2 v) :
    Returns a stock p f (cursor (ready fp) [.block [⟨.Return none,23,gp 23⟩]] ticks)
      (memory (frame empty x y) (a.budget.depth-2) t) v := by
  have live := (rootType (x := x) (y := y) h valid).2.1
  have leaveStep := leave (x := x) (y := y) h ok root live depth
  refine before (adv := {}) (lift (stmt := ⟨.Return none,23,gp 23⟩) f
    ⟨rfl,rfl,rfl,rfl⟩ leaveStep) ?_ (terminal (ticks := ticks+1) h)
  intro paid
  have left : ticks + 1 ≤ a.budget.steps := by
    simp only [spent,cursor,source,uncons,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at paid
    omega
  simp only [cursor,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
    Bool.false_eq_true,ite_false,show ¬ ticks+1 > a.budget.steps by omega]
  exact ⟨rfl,rfl⟩

theorem shallow (h : Shape p f g fp gp) (depth : ¬ 2 ≤ a.budget.depth) :
    Returns a stock p f ⟨Raw.start source 13 (closureCode fp),[],0⟩ u v := by
  let c : C := ⟨Raw.start source 13 (closureCode fp),[],0⟩
  have never (adv : Advice) : ∃ reason,
      (Raw.step source p a.budget adv c).status = .abort reason := by
    simp only [c,Raw.step,Raw.start,closureCode,dispatch,source,uncons,id_eq,fetch,
      callKind,locking,Bool.false_and,Bool.false_eq_true,if_false]
    split
    · exact ⟨_,rfl⟩
    simp only [plan,invoke,h.helper,h.helperCode]
    split
    · exact ⟨_,rfl⟩
    simp only [act,List.length_nil,show 0+1 ≥ a.budget.depth by omega,if_true]
    exact ⟨_,rfl⟩
  change Returns a stock p f c u v
  intro fuel out run
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [drive] at run
    dsimp only at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    rename_i d _
    obtain ⟨_,why⟩ := never d.advice
    simp only [why] at run
    split at run <;> contradiction

theorem closure (h : Shape p f g fp gp) (ordinary : LocalOp p callKind)
    (hr : Word r) (hs : Word z) (hx : Word x) (hy : Word y) :
    Returns a stock p f ⟨Raw.start source 13 (closureCode fp),[],0⟩
      (outer (stats r z) x y a.budget) (recValue r z x y) := by
  by_cases depth : 2 ≤ a.budget.depth
  · obtain ⟨t,trace,good,root⟩ := localRun h.localDecl gp hr hs hx hy
    have valid := updated h.stats hr hs hx hy
    have first := enterHelper (r := r) (s := z) (x := x) (y := y) h depth
    refine before (adv := {}) (lift (stmt := ⟨callKind,0,fp 0⟩) f ordinary first)
      (d := cursor (ready fp) [.block (code gp)] 1) ?_ ?_
    · intro paid
      have room : ¬ 0+1 > a.budget.steps := by
        simp only [spent,Raw.start,closureCode,source,uncons,id_eq,Option.isSome_some,
          Bool.true_and,decide_eq_false_iff_not] at paid
        omega
      have call : Raw.plan p {} ⟨callKind,0,fp 0⟩ = .call 16 false false (code gp) := by
        simp [Raw.plan,callKind,invoke,h.helper,h.helperCode]
      simp only [Raw.start,closureCode,id_eq,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
        Bool.false_eq_true,ite_false,room,call,act,List.length_nil,
        show ¬ 0+1 ≥ a.budget.depth by omega]
      exact ⟨trivial,rfl⟩
    exact segment (tail := [⟨.Return none,23,gp 23⟩]) h.helper trace fun _ =>
      returned h depth good root valid
  exact shallow h depth

#print axioms terminal
#print axioms returned
#print axioms shallow
#print axioms closure
end Makoto.S1.EchoLock.Record.RequestRun
