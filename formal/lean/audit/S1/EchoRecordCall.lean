import EchoRecordReturn

/-! Execute the nested call and both returns on the decoded program.
    The step and fuel bounds are independent of the counter values. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {t : Store}
  {r s x y : Int} {v : V} {b : Budget} {n ticks : Nat}

def ready (fp : Spans) : Raw.Frame Raw.Block :=
  ⟨13,[.block [⟨.Return none,1,fp 1⟩]],false,false⟩

theorem outerShape (h : Shape p f g fp gp) (ok : Fit p (.Refined 2) v) (hx : Word x) (hy : Word y) :
    Calls.shape p (outer v x y b) = true := by
  simp only [Calls.shape,Calls.State.acts,outer,frame,h.root,List.all_cons,slots h ok hx hy]
  rfl

theorem complete (h : Shape p f g fp gp) (valid : StatsRefinement.Valid p 2 v)
    :
    Calls.finish p (outer v x y b) Full.unit = true := by
  obtain ⟨_,_,_,intact⟩ := rootType (x := x) (y := y) h valid
  have clean : Calls.seen ([1,2] ++ targets.map Prod.fst) 0 (store v x y).locals = [] := by
    simp [Calls.seen,targets,store]
  have final : fits p false 64 f.ret Full.unit = true := by rw [h.rootRet]; rfl
  have live : Full.unit.live = true := by simp [Full.unit,Value.live,Value.every,filled]
  simp only [Calls.finish,outer,frame,h.root,clean,live,final]
  change (Calls.intact p f (store v x y) 0 && true) = true
  simp [intact]

theorem terminal (h : Shape p f g fp gp) (valid : StatsRefinement.Valid p 2 v)
    (hx : Word x) (hy : Word y) (steps : ticks + 1 ≤ b.steps) :
    finish p f b (n+1) ⟨ready fp,[],ticks⟩ (outer v x y b) v := by
  have result : Calls.perform p (outer v x y b) (.Return none) =
      .ok {data := outer v x y b,result := some Full.unit} := by
    simp only [Calls.perform,outer,frame,h.root,must,bind,Except.bind]
    rfl
  let c : C := ⟨ready fp,[],ticks⟩
  let a := outer v x y b
  have eff : effectAt source Calls.engine p f a c.live.stack =
      .ok {data := a,result := some Full.unit} := result
  have status : (Raw.step source p b {} c).status = .returned := by
    simp only [c,ready,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
      Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega]
    rfl
  have shape : Calls.engine.shape p f a = true :=
    outerShape h (rootType (x := x) (y := y) h valid).1 hx hy
  have final : Calls.engine.finish p f a Full.unit = true := complete (x := x) (y := y) h valid
  have free := unspent (.inr status)
  change finish p f b (n+1) c a v
  unfold finish
  rw [drive]
  simp only [free,Bool.false_eq_true,ite_false,eff,shape,ite_true,status,final]
  exact ⟨_,rfl,rfl,rfl⟩

theorem back (h : Shape p f g fp gp) (ok : Good p g t)
    (root : t.locals[0]? = some v) (valid : StatsRefinement.Valid p 2 v)
    (hx : Word x) (hy : Word y) (steps : ticks+2 ≤ b.steps) (depth : 2 ≤ b.depth) :
    finish p f b (n+2)
      (cursor (ready fp) [.block [⟨.Return none,23,gp 23⟩]] ticks)
      (memory (frame empty x y) (b.depth-2) t) v := by
  obtain ⟨fit,live,_⟩ := rootType (x := x) (y := y) h valid
  refine beforeStep (adv := {}) (leave h ok root live depth)
    (outerShape h fit hx hy) ?_ (terminal (n := n) (ticks := ticks+1) h valid hx hy (by omega))
  simp only [cursor,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
    Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega]
  exact ⟨rfl,rfl⟩

theorem execute (h : Shape p f g fp gp)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    finish p f b n ⟨Raw.start source 13 (closureCode fp),[],0⟩
      (outer (stats r s) x y b) (recValue r s x y) := by
  obtain ⟨t,trace,good,root⟩ := localRun h.localDecl gp hr hs hx hy
  have saved := suspended h hx hy
  have start := initialGood h.localDecl hr hs hx hy
  have valid := updated h.stats hr hs hx hy
  cases n with
  | zero => omega
  | succ n =>
    refine beforeStep (adv := {}) (enterHelper h depth) (shape h.helper saved start.typed)
      (d := cursor (ready fp) [.block (code gp)] 1) ?_ ?_
    · have call : Raw.plan p {} ⟨callKind,0,fp 0⟩ = .call 16 false false (code gp) := by
        simp [Raw.plan,callKind,invoke,h.helper,h.helperCode]
      simp only [Raw.start,closureCode,id_eq,Raw.step,dispatch,source,uncons,fetch,Bool.and_false,
        Bool.false_eq_true,ite_false,show ¬ 0+1 > b.steps by omega,call,act,List.length_nil,
        show ¬ 0+1 ≥ b.depth by omega]
      exact ⟨trivial,rfl⟩
    · refine trace.finish (tail := [⟨.Return none,23,gp 23⟩]) h.helper saved (by omega) (by omega) ?_
      intro ticks fuel' left extra
      obtain ⟨j,rfl⟩ : ∃ j, fuel' = j+2 := ⟨fuel'-2,by omega⟩
      exact back h good root valid hx hy (by omega) depth

end Makoto.S1.EchoLock.Record
