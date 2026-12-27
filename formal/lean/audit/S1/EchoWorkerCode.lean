import EchoWorkerSend

/-! The inner loop of serve_connection. Check the loan range, both
    break tests, the progress record, the bytes returned by send_all
    and the shift/writeback sites before applying the call model. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def sites : List Nat := [24,25,26,27,28,30,31,34,35,36,37,38,39,40,41,44,45,46]

def exactSite : Stmt → Bool
  | ⟨.RangeCheck ⟨4,[]⟩ (.Const (.Int "0" .Usize)) (.Copy 5) 20 21,24,_⟩ => true
  | ⟨.Call (some 22) (.Fn 20) [.Shared ⟨4,[.Range 20 21]⟩,.Value (.Const (.Int "4096" .Usize))] [],25,_⟩ => true
  | ⟨.Let 23 (.Use (.Copy 22)),26,_⟩ => true
  | ⟨.Let 24 (.Binary .Eq (.Copy 23) (.Const (.Int "0" .Usize))),27,_⟩ => true
  | ⟨.If (.Copy 24) [⟨.Break 0,29,_⟩] [],28,_⟩ => true
  | ⟨.Let 25 (.Binary .Eq (.Copy 23) (.Const (.Int "18446744073709551615" .Usize))),30,_⟩ => true
  | ⟨.If (.Copy 25) [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),32,_⟩,⟨.Break 0,33,_⟩] [],31,_⟩ => true
  | ⟨.Let 26 (.Struct 0 [.Const (.Int "0" .Usize),.Const (.Int "0" .Usize),.Const (.Int "0" .I64)]),34,_⟩ => true
  | ⟨.Call (some 27) (.Fn 5) [.Value (.Copy 0),.Shared ⟨4,[]⟩,.Value (.Copy 23),.Mut ⟨26,[]⟩] [],35,_⟩ => true
  | ⟨.Let 28 (.Use (.Copy 27)),36,_⟩ => true
  | ⟨.Let 29 (.Cast (.Copy 28) .U64 false),37,_⟩ => true
  | ⟨.Let 30 (.Binary .Add (.Copy 17) (.Copy 29)),38,_⟩ => true
  | ⟨.Assign ⟨17,[]⟩ (.Copy 30),39,_⟩ => true
  | ⟨.Let 31 (.Binary .Lt (.Copy 28) (.Copy 23)),40,_⟩ => true
  | ⟨.If (.Copy 31) [⟨.Assign ⟨18,[]⟩ (.Const (.Bool true)),42,_⟩,⟨.Break 0,43,_⟩] [],41,_⟩ => true
  | ⟨.Call none (.Fn 6) [.Mut ⟨4,[]⟩,.Value (.Copy 23),.Value (.Copy 5)] [],44,_⟩ => true
  | ⟨.Let 32 (.Binary .Sub (.Copy 5) (.Copy 23)),45,_⟩ => true
  | ⟨.Assign ⟨5,[]⟩ (.Copy 32),46,_⟩ => true
  | _ => false

def instructions (f : Func) : Option Block := do
  let code ← f.body
  let ⟨.While _ _ _ _ outer _,3,_⟩ ← code[3]? | none
  let ⟨.While [⟨.Let 19 (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))),23,_⟩]
    (.Copy 19) _ _ body _,22,_⟩ ← outer[15]? | none
  return body

def recognized (body : Block) : Bool :=
  decide (body.map Stmt.site = sites) && body.all exactSite

def check (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun f => (instructions f).any recognized

structure Loop (p : Schema.Program) (f : Func) (body : Block) : Prop where
  worker : p.fns[7]? = some f
  code : instructions f = some body
  order : body.map Stmt.site = sites
  each : ∀ s ∈ body, exactSite s = true

theorem verified {p : Schema.Program} (ok : check p = true) : ∃ f body, Loop p f body := by
  simp only [check,recognized,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨f,worker,code,got,order,each⟩ := ok
  exact ⟨f,code,worker,got,order,each⟩

#print axioms verified
end Makoto.S1.HostLive.StaticFlow.Worker
