import GateRawPath

/-! The status short circuit and both branches of the predicate test,
    including the actual call, callee instructions and return. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store}
  {obs : Obs} {w : World} {rs : Replies} {n : Nat} {a : Host.State}
  {tail : Stack} {x : Int}

def inPredicate (code : Raw.Block) (returnTo : Stack) (n : Nat) : Cursor :=
  ⟨⟨8,[.block code],false,false⟩,[(control returnTo n).live],n⟩

theorem predicatePath {span : Span} {code : Raw.Block}
    (h : Shape p f g sp gp) (ok : Good s) (here : s.locals[6]? = some (number x .U8)) :
    Path p f obs (atMain (.block (⟨selectKind,8,span⟩::code) :: tail) n s w rs)
      (atMain (.block code :: tail) (n+3) (put s 7 (bit (x != 0))) w rs) none := by
  let up := Raw.Cont.block code :: tail
  let c := inPredicate (predicate gp) up (n+1)
  let d := inPredicate [⟨.Return (some (.Copy 1)),1,gp 1⟩] up (n+2)
  have call : Advances p {} (control (.block (⟨selectKind,8,span⟩::code) :: tail) n) c none := by
    intro m room
    have enough : ¬ n+1 > m := by change n < m at room; omega
    simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,selectKind,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough,Raw.plan,Raw.invoke,h.pred,h.code]
    rfl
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
  exact .thenDo (.ordinary (activate h here) call)
    (.thenDo (.ordinary (comparison h) comparisonStep) (.ordinary (resume h ok) returnStep))

theorem onSuccess (h : Shape p f g sp gp) (ok : LoopStore s a) :
    ∃ t, LoopStore t a ∧ t.locals[4]? = some (bit (GateLoop.byte a.buf != 0)) ∧
      Path p f obs (atMain (.block (test sp) :: tail) n s w rs)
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
  have byte : v.locals[6]? = some (number x .U8) := putEq hu.toGood (by decide) _
  have decision : y.locals[7]? = some (bit (x != 0)) := putEq hv.toGood (by decide) _
  refine ⟨t,ht,putEq hy.toGood (by decide) _,?_⟩
  unfold test
  refine .thenDo (localNext h rfl (bounds ok.toGood (by decide) h.five ok.view) rfl rfl) ?_
  have fetched := execLet f hu.toGood (by decide : 6 < 10)
    (indexed ok.toGood (by decide : 5 < 10) (by decide) ok.view) (numberLive _ _)
  refine .thenDo (localNext h rfl fetched rfl rfl) ?_
  refine .thenDo (predicatePath h hv.toGood byte) ?_
  refine .thenDo (localNext h rfl (copyLet f hy.toGood (by decide) decision (bitLive _)) rfl rfl) ?_
  exact pop

theorem onFailure (h : Shape p f g sp gp) (ok : LoopStore s a) :
    ∃ t, LoopStore t a ∧ t.locals[4]? = some (bit false) ∧
      Path p f obs (atMain (.block (skip sp) :: tail) n s w rs)
        (atMain tail (n+1) t w rs) none := by
  have did := execLet f ok.toGood (by decide : 4 < 10)
    (rv := .Use (.Const (.Bool false))) (by rfl) (bitLive false)
  refine ⟨put s 4 (bit false),ok.move (by decide) (bitFree _),putEq ok.toGood (by decide) _,?_⟩
  unfold skip
  exact .thenDo (localNext h rfl did rfl rfl) pop

theorem guardPath (h : Shape p f g sp gp) (ok : LoopStore s a)
    (status : s.locals[1]? = some (number a.status .I64)) :
    ∃ t m, LoopStore t a ∧ t.locals[4]? = some (bit (GateLoop.accepts a)) ∧
      Path p f obs (atMain (.block (rest sp) :: tail) n s w rs)
        (atMain (.block (decideExit sp) :: tail) m t w rs) none := by
  let u := put s 2 (number a.status .I64)
  let v := put u 3 (bit (a.status == 0))
  have hu : LoopStore u a := ok.move (by decide) (numberFree _ _)
  have hv : LoopStore v a := hu.move (by decide) (bitFree _)
  have arg : u.locals[2]? = some (number a.status .I64) := putEq ok.toGood (by decide) _
  have decision : v.locals[3]? = some (bit (a.status == 0)) := putEq hu.toGood (by decide) _
  have start : Path p f obs (atMain (.block (rest sp) :: tail) n s w rs)
      (atMain (.block (if a.status == 0 then test sp else skip sp) ::
        .block (decideExit sp) :: tail) (n+3) v w rs) none := by
    unfold rest
    refine .thenDo (localNext h rfl (copyLet f ok.toGood (by decide : 2 < 10) status
      (numberLive _ _)) rfl rfl) ?_
    have cmp := execLet f hu.toGood (by decide : 3 < 10) (compareStatus u arg) (bitLive _)
    exact .thenDo (localNext h rfl cmp rfl rfl) (branchAt h decision)
  cases testStatus : a.status == 0 with
  | true =>
    rw [testStatus,if_pos rfl] at start
    obtain ⟨t,ht,result,path⟩ := onSuccess (obs := obs) (w := w) (rs := rs)
      (n := n+3) (tail := .block (decideExit sp) :: tail) h hv
    exact ⟨t,_,ht,by simpa only [GateLoop.accepts,testStatus,Bool.true_and] using result,
      start.thenDo path⟩
  | false =>
    rw [testStatus,if_neg (by decide)] at start
    obtain ⟨t,ht,result,path⟩ := onFailure (obs := obs) (w := w) (rs := rs)
      (n := n+3) (tail := .block (decideExit sp) :: tail) h hv
    exact ⟨t,_,ht,by simpa only [GateLoop.accepts,testStatus,Bool.false_and] using result,
      start.thenDo path⟩

end Makoto.S1.GateRaw
