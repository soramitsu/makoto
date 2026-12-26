import GateRawTypedPath

/-! Type preservation through the status test, the predicate frame,
    both checked byte loads and the return to the caller. -/
namespace Makoto.S1.GateRaw.Typed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store}
  {obs : Obs} {w : World} {rs : Replies} {n : Nat} {a : Host.State}
  {tail : Stack} {x : Int}

theorem predicatePath {span : Span} {code : Raw.Block}
    (h : Decl p f g sp gp) (ok : Good s) (typed : Typed p f s)
    (here : s.locals[6]? = some (number x .U8)) :
    Walk p f obs (atMain (.block (⟨selectKind,8,span⟩::code) :: tail) n s w rs)
      (atMain (.block code :: tail) (n+3) (put s 7 (bit (x != 0))) w rs) none := by
  let up := Raw.Cont.block code :: tail
  let c := inPredicate (predicate gp) up (n+1)
  let d := inPredicate [⟨.Return (some (.Copy 1)),1,gp 1⟩] up (n+2)
  have arg := h.atSlot (ty := .Int .U8) typed here rfl
  have enter := childShape (v := empty) h typed arg rfl
  have compared := childShape (v := bit (x != 0)) h typed arg rfl
  have resumed := h.putAt (i := 7) (ty := .Bool) (v := bit (x != 0)) typed rfl rfl
  have call : Advances p {} (control (.block (⟨selectKind,8,span⟩::code) :: tail) n) c none := by
    refine advance (op := .call 8 false false (predicate gp)) ?_ rfl (fun _ => rfl)
    simp [selectKind,Raw.plan,Raw.invoke,h.pred,h.code]
  have comparisonStep : Advances p {} c d none := by
    intro m room
    have enough : ¬ n+2 > m := by change n+1 < m at room; omega
    simp only [Raw.step,c,inPredicate,predicate,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough]
    rfl
  have returnStep : Advances p {} d (control up (n+3)) none := by
    intro m room
    have enough : ¬ n+3 > m := by change n+2 < m at room; omega
    simp only [Raw.step,d,inPredicate,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough]
    rfl
  exact .thenDo (.ordinary (activate h.toShape here) enter call)
    (.thenDo (.ordinary (comparison h.toShape) compared comparisonStep)
      (.ordinary (resume h.toShape ok) (frameShape h resumed) returnStep))

theorem onSuccess (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s) :
    ∃ t, LoopStore t a ∧ Typed p f t ∧ t.locals[4]? = some (bit (GateLoop.byte a.buf != 0)) ∧
      Walk p f obs (atMain (.block (test sp) :: tail) n s w rs)
        (atMain tail (n+6) t w rs) none := by
  let x := GateLoop.byte a.buf
  let u := mark s 5
  let v := put u 6 (number x .U8)
  let y := put v 7 (bit (x != 0))
  let t := put y 4 (bit (x != 0))
  have hu : LoopStore u a := ok.checkedAt (by decide)
  have hv : LoopStore v a := hu.move (by decide) (numberFree _ _)
  have hy : LoopStore y a := hv.move (by decide) (bitFree _)
  have ht : LoopStore t a := hy.move (by decide) (bitFree _)
  have tu : Typed p f u := h.markAt typed rfl
  have tv : Typed p f v := h.putAt tu rfl (byteFits p ok.one)
  have ty : Typed p f y := h.putAt (ty := .Bool) tv rfl rfl
  have tt : Typed p f t := h.putAt (ty := .Bool) ty rfl rfl
  have byte : v.locals[6]? = some (number x .U8) := putEq hu.toGood (by decide) _
  have decision : y.locals[7]? = some (bit (x != 0)) := putEq hv.toGood (by decide) _
  refine ⟨t,ht,tt,putEq hy.toGood (by decide) _,?_⟩
  unfold test
  refine .thenDo (nextOp h rfl (bounds ok.toGood (by decide) h.five ok.view) tu rfl rfl) ?_
  have fetched := execLet f hu.toGood (by decide : 6 < 10)
    (indexed ok.toGood (by decide : 5 < 10) (by decide) ok.view) (numberLive _ _)
  refine .thenDo (nextOp h rfl fetched tv rfl rfl) ?_
  refine .thenDo (predicatePath h hv.toGood tv byte) ?_
  refine .thenDo (nextOp h rfl (copyLet f hy.toGood (by decide) decision (bitLive _)) tt rfl rfl) ?_
  exact pop h tt

theorem onFailure (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s) :
    ∃ t, LoopStore t a ∧ Typed p f t ∧ t.locals[4]? = some (bit false) ∧
      Walk p f obs (atMain (.block (skip sp) :: tail) n s w rs)
        (atMain tail (n+1) t w rs) none := by
  have did := execLet f ok.toGood (by decide : 4 < 10)
    (rv := .Use (.Const (.Bool false))) (by rfl) (bitLive false)
  have tt := h.putAt (i := 4) (ty := .Bool) (v := bit false) typed rfl rfl
  refine ⟨put s 4 (bit false),ok.move (by decide) (bitFree _),tt,putEq ok.toGood (by decide) _,?_⟩
  unfold skip
  exact .thenDo (nextOp h rfl did tt rfl rfl) (pop h tt)

theorem guardPath (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s)
    (status : s.locals[1]? = some (number a.status .I64)) :
    ∃ t m, LoopStore t a ∧ Typed p f t ∧ t.locals[4]? = some (bit (GateLoop.accepts a)) ∧
      Walk p f obs (atMain (.block (rest sp) :: tail) n s w rs)
        (atMain (.block (decideExit sp) :: tail) m t w rs) none := by
  let u := put s 2 (number a.status .I64)
  let v := put u 3 (bit (a.status == 0))
  have hu : LoopStore u a := ok.move (by decide) (numberFree _ _)
  have hv : LoopStore v a := hu.move (by decide) (bitFree _)
  have tu : Typed p f u := h.putAt (ty := .Int .I64) typed rfl (h.atSlot typed status rfl)
  have tv : Typed p f v := h.putAt (ty := .Bool) tu rfl rfl
  have arg : u.locals[2]? = some (number a.status .I64) := putEq ok.toGood (by decide) _
  have decision : v.locals[3]? = some (bit (a.status == 0)) := putEq hu.toGood (by decide) _
  have start : Walk p f obs (atMain (.block (rest sp) :: tail) n s w rs)
      (atMain (.block (if a.status == 0 then test sp else skip sp) ::
        .block (decideExit sp) :: tail) (n+3) v w rs) none := by
    unfold rest
    refine .thenDo (nextOp h rfl (copyLet f ok.toGood (by decide : 2 < 10) status
      (numberLive _ _)) tu rfl rfl) ?_
    have cmp := execLet f hu.toGood (by decide : 3 < 10) (compareStatus u arg) (bitLive _)
    exact .thenDo (nextOp h rfl cmp tv rfl rfl) (choose h tv decision)
  cases testStatus : a.status == 0 with
  | true =>
    rw [testStatus,if_pos rfl] at start
    obtain ⟨t,ht,tt,result,path⟩ := onSuccess (obs := obs) (w := w) (rs := rs)
      (n := n+3) (tail := .block (decideExit sp) :: tail) h hv tv
    exact ⟨t,_,ht,tt,by simpa only [GateLoop.accepts,testStatus,Bool.true_and] using result,
      start.thenDo path⟩
  | false =>
    rw [testStatus,if_neg (by decide)] at start
    obtain ⟨t,ht,tt,result,path⟩ := onFailure (obs := obs) (w := w) (rs := rs)
      (n := n+3) (tail := .block (decideExit sp) :: tail) h hv tv
    exact ⟨t,_,ht,tt,by simpa only [GateLoop.accepts,testStatus,Bool.false_and] using result,
      start.thenDo path⟩

theorem finishPath (h : Decl p f g sp gp) (ok : LoopStore s a) (typed : Typed p f s) :
    ∃ t, LoopStore t a ∧ Typed p f t ∧
      Walk p f obs (atMain (exitStack sp) n s w rs)
        (atMain doneStack (n+3) t w rs) (some (number (GateLoop.byte a.buf) .U8)) := by
  let x := GateLoop.byte a.buf
  let u := mark s 8
  let t := put u 9 (number x .U8)
  have hu : LoopStore u a := ok.checkedAt (by decide)
  have ht : LoopStore t a := hu.move (by decide) (numberFree _ _)
  have tu : Typed p f u := h.markAt typed rfl
  have tt : Typed p f t := h.putAt tu rfl (byteFits p ok.one)
  have byte : t.locals[9]? = some (number x .U8) := putEq hu.toGood (by decide) _
  refine ⟨t,ht,tt,?_⟩
  unfold exitStack ending
  refine .thenDo (nextOp h rfl (bounds ok.toGood (by decide) h.eight ok.view) tu rfl rfl) ?_
  have fetched := execLet f hu.toGood (by decide : 9 < 10)
    (indexed ok.toGood (by decide : 8 < 10) (by decide) ok.view) (numberLive _ _)
  exact .thenDo (nextOp h rfl fetched tt rfl rfl)
    (.ordinary (returnValue h.toShape byte) (frameShape h tt) (advance rfl rfl (fun _ => rfl)))

end Makoto.S1.GateRaw.Typed
