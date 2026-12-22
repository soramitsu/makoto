import LoanControlVC

/-! Connect arbitrary accepted bodies to the borrower component without
assuming count has a particular loop, a particular number of calls,
or the scalar projection of any other procedure. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Control
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def probe (k : Schema.StmtKind) : Schema.Stmt := ⟨k,0,⟨0,0,0⟩⟩

def services (p : Schema.Program) : Option (Mixed.Plan × Mixed.Plan × Mixed.Plan) := do
  let f ← p.fns[10]?
  guard (f.intrinsic.isNone && f.effects.isEmpty && !f.mayDiverge)
  let [before,⟨.Let 2 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .U8))),_,_⟩,
       ⟨.Return (some (.Copy 2)),_,_⟩] := (← f.body) | none
  let .Call none (.Fn 8) [.Mut ⟨1,[]⟩] [] := before.kind | none
  let inner := probe (.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] [])
  let outer := probe (.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [])
  return (← Mixed.atCall p inner,← Mixed.atCall p outer,← Mixed.atCall p before)

def Interface (p : Schema.Program) :=
  graph p = some (Sequence.Demo.series 1) ∧ services p = some (loopCall,dispatch,dispatch)

theorem original : Interface merged := ⟨linked.loans,by core_refl⟩

def invoke (p : Schema.Program) (o : Sequence.Orders) (s : Frame) : Loop.Op → Option Frame
  | .step => do
    let g ← graph p
    let (plan,_,before) ← services p
    let (base,entry) ← send s {plan with dst := none}
    let restored ← dispatchSuspended g o before entry
    let z ← decrement restored
    Mixed.finish plan base restored z
  | .dispatch => do
    let g ← graph p
    let (_,plan,_) ← services p
    dispatchSuspended g o plan s
  | op => Loop.applyOp p o s op

def machine (p : Schema.Program) : Model Frame (List Loop.Op) Choice Value :=
  {model p with run := fun c ops s => ops.foldlM (invoke p c.val) s}

theorem interface_model {p : Schema.Program} (link : Interface p) : machine p = model merged := by
  have run (o : Sequence.Orders) : invoke p o = Loop.applyOp merged o := by
    funext s op
    cases op <;> try rfl
    · simp only [invoke,Loop.applyOp,suspendedStep,link.1,link.2,linked.loans,linked.calls]
    · simp only [invoke,Loop.applyOp,suspendedExit,link.1,link.2,linked.loans,linked.calls]
  simp only [machine,model,run,Loop.block]

def execute (p : Schema.Program) (id limit : Nat) (o : Nat → Choice) (s : Frame)
    (fuel : Nat) : Option (Done Frame Value) := do
  let code ← decode p id limit
  Control.eval (machine p) o fuel code s 0

def Good (p : Schema.Program) (id limit : Nat) (s : Frame)
    (result : Option Value → Frame → Prop) (o : Nat → Choice) :=
  ∃ code v t i, decode p id limit = some code ∧ result v t ∧ t 0 = s 0 ∧
    (∃ bound, ∀ fuel, bound ≤ fuel → execute p id limit o s fuel = some ⟨.ret v,t,i⟩) ∧
    ∀ z, Control.Path (tick (machine p) o) (.enter code [] s 0) z →
      Control.Path (tick (machine p) o) z (.unwind ⟨.ret v,t,i⟩ []) ∧
      (z = .unwind ⟨.ret v,t,i⟩ [] ∨ ∃ y, tick (machine p) o z = some y)

theorem arbitrary_body {p : Schema.Program} {id limit : Nat} {init : Frame → Prop}
    {result : Option Value → Frame → Prop} {s : Frame}
    (link : Interface p) (valid : Valid p id limit init result)
    (start : init s) (o : Nat → Choice) : Good p id limit s result o := by
  obtain ⟨l,c,_,decoded,check⟩ := valid
  have ok := discharge (q' := returns (fun v t => result v t ∧ t 0 = s 0)) linked (check s start)
    (by intro e t post same; cases e <;> first | exact False.elim post | exact ⟨post,same⟩)
  rw [← interface_model link] at ok
  obtain ⟨⟨label,t,i⟩,post,bound,runAll⟩ := Control.sound (o := o) (i := 0) ok
  cases label with
  | normal | jump _ _ => exact False.elim post
  | ret v =>
    have path := simulation [] (runAll bound (Nat.le_refl _))
    refine ⟨c,v,t,i,decoded,post.1,post.2,⟨bound,?_⟩,?_⟩
    · exact fun f le => by simp [execute,decoded,runAll f le]
    intro z reached
    refine ⟨path.resume rfl reached,?_⟩
    rcases path.progress rfl reached with halted | ⟨y,next,_⟩
    · exact .inl halted
    · exact .inr ⟨y,next⟩

theorem from_bytes {raw : Windows.CoreBytes.Bytes} {p : Schema.Program}
    (projected : Windows.CoreBytes.Projected raw Schema.decode p) (link : Interface p)
    {id limit : Nat} {init : Frame → Prop} {result : Option Value → Frame → Prop}
    (valid : Valid p id limit init result) :
    ∀ prog, Windows.CoreBytes.Projected raw Schema.decode prog →
      ∀ s, init s → ∀ o, Good prog id limit s result o := by
  intro prog checked s start o
  cases projected.unique checked
  exact arbitrary_body link valid start o

#print axioms original
#print axioms interface_model
#print axioms arbitrary_body
#print axioms from_bytes
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
