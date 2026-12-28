import GateRawBranch

/-! The actual loop cursor, including the initial entry, both re-entry
    phases, break unwind, final checked byte load and return. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store}
  {obs : Obs} {w : World} {rs : Replies} {n : Nat} {a : Host.State} {r : Host.Reply}

def loop (sp : Spans) : Raw.Loop := ⟨1,[],.Const (.Bool true),[],[],body sp⟩
def exitStack (sp : Spans) : Stack := [.block (ending sp)]
def inLoop (sp : Spans) : Stack := .loop (loop sp) .body false :: exitStack sp
def atCall (sp : Spans) : Stack := .block (body sp) :: inLoop sp
def atGuard (sp : Spans) : Stack := .block (decideExit sp) :: inLoop sp
def doneStack : Stack := [.block []]

theorem top (flag : Bool) :
    Path p f obs (atMain (.loop (loop sp) .top flag :: exitStack sp) n s w rs)
      (atMain (atCall sp) (n+1) s w rs) none := by
  let k : Stack := .loop (loop sp) .head false :: exitStack sp
  have enter : Advances p {} (control (.loop (loop sp) .top flag :: exitStack sp) n)
      (control (.block [] :: k) (n+1)) none := by
    intro m room
    have enough : ¬ n+1 > m := by change n < m at room; omega
    simp only [Raw.step,control,Raw.dispatch,Raw.phaseStep,enough,ite_false]
    rfl
  have test : Path p f obs (atMain k (n+1) s w rs) (atMain (atCall sp) (n+1) s w rs) none :=
    .ordinary (a := {condition := true}) rfl (fun _ _ => rfl)
  exact .thenDo (.ordinary rfl enter) (.thenDo pop test)

theorem start (h : Shape p f g sp gp) :
    Path p f obs (atMain [.block (drawCode sp)] 0 initial w rs)
      (atMain (atCall sp) 3 first w rs) none := by
  let kind := StmtKind.While [] (.Const (.Bool true)) [] [] (body sp) false
  let k : Stack := [.block (⟨kind,1,sp 1⟩ :: ending sp)]
  let t : Stack := .loop (loop sp) .top true :: exitStack sp
  have stmt : Raw.Full.perform f first kind = .ok {data := first} := rfl
  have enter : Advances p {} (control k 1) (control t 2) none := by
    intro m room
    have enough : ¬ 2 > m := by change 1 < m at room; omega
    simp only [Raw.step,k,kind,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Raw.locking,
      Bool.false_and,Bool.false_eq_true,ite_false,enough]
    rfl
  exact .thenDo (localNext h rfl (setup f) rfl rfl)
    (.thenDo (.ordinary (simpleAt h.main rfl stmt) enter) (top true))

theorem host (h : Shape p f g sp gp) (ok : LoopStore s a)
    (allowed : Host.Admitted obs (GateRandom.request 1 GateLive.inputs) a r) :
    let b := GateLoop.advance GateLive.inputs a r
    let t := HostLive.write s 1 (some 0) b
    LoopStore t b ∧ t.locals[1]? = some (number b.status .I64) ∧
      Path p f obs (atMain (atCall sp) n s w (r::rs))
        (atMain (.block (rest sp) :: inLoop sp) (n+1) t (Host.charge .random w) rs) none := by
  have pre := ok.ready h
  obtain ⟨ran,_,_,one,status,_⟩ := GateLive.round pre ok.one allowed w
  refine ⟨ok.after one (HostLive.safe pre ran).store,status,.host ran ?_⟩
  obtain ⟨g,found,noBody⟩ := h.host
  intro m room
  have enough : ¬ n+1 > m := by change n < m at room; omega
  simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,GateLive.kind,
    Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough,Raw.plan,Raw.invoke,found,noBody]
  rfl

theorem again (h : Shape p f g sp gp) (here : s.locals[4]? = some (bit false)) :
    Path p f obs (atMain (atGuard sp) n s w rs)
      (atMain (atCall sp) (n+2) s w rs) none := by
  have next : Path p f obs (atMain (inLoop sp) (n+1) s w rs)
      (atMain (.loop (loop sp) .top false :: exitStack sp) (n+1) s w rs) none :=
    .ordinary (a := {}) rfl (fun _ _ => rfl)
  unfold atGuard decideExit
  exact .thenDo (branchAt h here) (.thenDo pop (.thenDo pop (.thenDo next (top false))))

theorem breakLoop (h : Shape p f g sp gp) (here : s.locals[4]? = some (bit true)) :
    Path p f obs (atMain (atGuard sp) n s w rs)
      (atMain (exitStack sp) (n+2) s w rs) none := by
  let k : Stack := .block (leave sp) :: .block [] :: inLoop sp
  have jump : Advances p {} (control k (n+1)) (control (exitStack sp) (n+2)) none := by
    intro m room
    have enough : ¬ n+2 > m := by change n+1 < m at room; omega
    simp only [Raw.step,control,k,leave,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough]
    rfl
  have stmt : Raw.Full.perform f s (.Break 0) = .ok {data := s} := rfl
  unfold atGuard decideExit
  exact .thenDo (branchAt h here) (.ordinary (simpleAt h.main rfl stmt) jump)

theorem finishPath (h : Shape p f g sp gp) (ok : LoopStore s a) :
    ∃ t, LoopStore t a ∧
      Path p f obs (atMain (exitStack sp) n s w rs)
        (atMain doneStack (n+3) t w rs) (some (number (GateLoop.byte a.buf) .U8)) := by
  let x := GateLoop.byte a.buf
  let u := mark s 8
  let t := put u 9 (number x .U8)
  have hu : LoopStore u a := ok.checkedAt (by decide)
  have ht : LoopStore t a := hu.move (by decide) (numberFree _ _)
  have byte : t.locals[9]? = some (number x .U8) := putEq hu.toGood (by decide) _
  have ret : Advances p {} (control [.block [⟨.Return (some (.Copy 9)),15,sp 15⟩]] (n+2))
      (control doneStack (n+3)) (some (number x .U8)) := by
    intro m room
    have enough : ¬ n+3 > m := by change n+2 < m at room; omega
    simp only [Raw.step,control,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,enough]
    rfl
  refine ⟨t,ht,?_⟩
  unfold exitStack ending
  refine .thenDo (localNext h rfl (bounds ok.toGood (by decide) h.eight ok.view) rfl rfl) ?_
  have fetched := execLet f hu.toGood (by decide : 9 < 10)
    (indexed ok.toGood (by decide : 8 < 10) (by decide) ok.view) (numberLive _ _)
  exact .thenDo (localNext h rfl fetched rfl rfl) (.ordinary (returnValue h byte) ret)

end Makoto.S1.GateRaw
