import GateRawData

/-! Exact body shapes, with source spans left free. The predicate uses the
    same two-activation call engine and byte comparison as ordinary Core. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

abbrev Spans := Nat → Schema.Span

def check (i : Nat) : Schema.StmtKind := .BoundsCheck i (.Const (.Int "0" .Usize)) ⟨0,[]⟩
def fetch (i j : Nat) : Schema.StmtKind := .Let j (.Load ⟨0,[.Index i]⟩)
def selectKind : Schema.StmtKind := .Call (some 7) (.Fn 8) [.Value (.Copy 6)] []
def predicate (gp : Spans) : Raw.Block :=
  [⟨.Let 1 (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8))),0,gp 0⟩,
   ⟨.Return (some (.Copy 1)),1,gp 1⟩]
def test (sp : Spans) : Raw.Block :=
  [⟨check 5,6,sp 6⟩,⟨fetch 5 6,7,sp 7⟩,⟨selectKind,8,sp 8⟩,⟨.Let 4 (.Use (.Copy 7)),9,sp 9⟩]
def skip (sp : Spans) : Raw.Block := [⟨.Let 4 (.Use (.Const (.Bool false))),10,sp 10⟩]
def leave (sp : Spans) : Raw.Block := [⟨.Break 0,12,sp 12⟩]
def decideExit (sp : Spans) : Raw.Block := [⟨.If (.Copy 4) (leave sp) [],11,sp 11⟩]
def rest (sp : Spans) : Raw.Block :=
  [⟨.Let 2 (.Use (.Copy 1)),3,sp 3⟩,
   ⟨.Let 3 (.Binary .Eq (.Copy 2) (.Const (.Int "0" .I64))),4,sp 4⟩,
   ⟨.If (.Copy 3) (test sp) (skip sp),5,sp 5⟩] ++ decideExit sp
def body (sp : Spans) : Raw.Block := ⟨GateLive.kind,2,sp 2⟩ :: rest sp
def ending (sp : Spans) : Raw.Block :=
  [⟨check 8,13,sp 13⟩,⟨fetch 8 9,14,sp 14⟩,⟨.Return (some (.Copy 9)),15,sp 15⟩]
def initKind : Schema.StmtKind := .Let 0 (.Repeat (.Const (.Int "0" .U8)) 1)
def drawCode (sp : Spans) : Raw.Block :=
  ⟨initKind,0,sp 0⟩ :: ⟨.While [] (.Const (.Bool true)) [] [] (body sp) false,1,sp 1⟩ :: ending sp

def initial : Store := ⟨List.replicate 10 empty,[],[]⟩
def first : Store := put initial 0 (array 0)

structure Shape (p : Schema.Program) (f g : Schema.Func) (sp gp : Spans) : Prop where
  main : p.fns[5]? = some f
  draw : f.body = some (drawCode sp)
  args : f.params = []
  result : f.ret = .Int .U8
  start : Calls.prepare p f [] = some initial
  five : Raw.Full.checked f 5 = true
  eight : Raw.Full.checked f 8 = true
  pred : p.fns[8]? = some g
  code : g.body = some (predicate gp)
  signature : Calls.signature g = true
  params : g.params = [⟨0,.Value⟩]
  size : g.locals.length = 2
  ret : g.ret = .Bool
  host : ∃ r, p.fns[9]? = some r ∧ r.body = none
  ready : HostLive.prepare p f first GateLive.kind = some (GateLive.site [0])

def frame (s : Store) : Calls.State := ⟨⟨5,s,[],[],none⟩,Calls.noInput,[],1⟩
def child (s : Store) (x : Int) (v : Raw.Full.Value) : Calls.State :=
  ⟨⟨8,⟨[number x .U8,v],[],[]⟩,[],[],some 7⟩,Calls.noInput,[(frame s).live],0⟩

variable {p : Schema.Program} {f g : Schema.Func} {sp gp : Spans} {s t : Store}
  {i : Nat} {x : Int} {b : Bool} {k : StmtKind} {a : Raw.Advice}

def direct : StmtKind → Bool
  | .Let .. | .BoundsCheck .. | .If .. | .While .. | .Break .. => true
  | _ => false

theorem simpleAt (where' : p.fns[5]? = some f) (is : direct k = true)
    (did : Raw.Full.perform f s k = .ok {data := t, advice := a}) :
    Calls.perform p (frame s) k = .ok {data := frame t, advice := a} := by
  have free : ((Calls.touched k).all fun l => !((frame s).live.views.contains l)) = true := by
    simp [frame]
  unfold Calls.perform
  rw [free]
  simp only [frame,where',must,require,ite_true,bind,Except.bind]
  cases k <;> try contradiction
  all_goals simp only [Calls.inside,did]; rfl

theorem decideAt (f : Schema.Func) (yes no : Raw.Block) (here : s.locals[i]? = some (bit b)) :
    Raw.Full.perform f s (.If (.Copy i) yes no) = .ok {data := s, advice := {condition := b}} := by
  rw [Raw.Full.perform,Raw.Full.branch,copy here (by simp) (by simp)]
  rfl

theorem activate (h : Shape p f g sp gp) (here : s.locals[6]? = some (number x .U8)) :
    Calls.perform p (frame s) selectKind = .ok {data := child s x empty} := by
  have lent : Calls.lend p (Calls.elems p g) s 0 g.params [.Value (.Copy 6)] =
      some ([number x .U8],[],[],s) := by
    rw [h.params,Calls.lend,Calls.pass,copy here (by simp) (by simp)]
    rfl
  unfold Calls.perform
  simp only [frame,selectKind,h.main,must,bind,Except.bind]
  change Calls.reach p (frame s) (some 7) 8 [.Value (.Copy 6)] [] = _
  simp only [Calls.reach,Calls.opOf,Calls.output,Calls.readTarget,h.pred,h.code,
    Option.isSome_some,Bool.true_or,ite_true,Bool.false_eq_true,ite_false,must,bind,Except.bind]
  simp only [Calls.call,frame,h.pred,h.signature,h.size,lent,must,bind,Except.bind]
  rfl

theorem comparison (h : Shape p f g sp gp) :
    Calls.perform p (child s x empty) (.Let 1 (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8)))) =
      .ok {data := child s x (bit (x != 0))} := by
  let u : Store := ⟨[number x .U8,empty],[],[]⟩
  have cmp := compareByte (x := x) u rfl
  have set : Raw.Full.assign u ⟨1,[]⟩ (bit (x != 0)) = some ⟨[number x .U8,bit (x != 0)],[],[]⟩ := by
    simp [Raw.Full.assign,locate,u,resolve,Raw.Full.get,Raw.Full.patch,Store.replace,guard,
      empty,Raw.Full.Value.owners,Kind.owns]
  have act : Raw.Full.perform g u (.Let 1 (.Binary .Ne (.Copy 0) (.Const (.Int "0" .U8)))) =
      .ok {data := ⟨[number x .U8,bit (x != 0)],[],[]⟩} := by
    rw [Raw.Full.perform,cmp]
    simp only [bind,Except.bind,set,must]
    rfl
  unfold Calls.perform
  simp only [child,h.pred,must,bind,Except.bind]
  unfold u at act
  simp only [Calls.inside,act]
  rfl

theorem resume (h : Shape p f g sp gp) (ok : Good s) :
    Calls.perform p (child s x (bit b)) (.Return (some (.Copy 1))) =
      .ok {data := frame (put s 7 (bit b))} := by
  let u : Store := ⟨[number x .U8,bit b],[],[]⟩
  have read := copy (s := u) (i := 1) (v := bit b) rfl (bitLive b) (bitFree b)
  have ret : Calls.resume (frame s).live (some 7) [] (bit b) = some (put s 7 (bit b)) := by
    exact setOk ok (by decide) (bitLive b)
  have noneLeft : Calls.seen [] 0 u.locals = [] := by simp [Calls.seen,u]
  have result : fits p false 64 g.ret (bit b) = true := by rw [h.ret]; rfl
  unfold u at read noneLeft
  simp only [Calls.perform,child,h.pred,read,must,bind,Except.bind,Calls.answer,Calls.collect,
    noneLeft,bitLive,result,ret]
  rfl

theorem returnValue (h : Shape p f g sp gp) (here : s.locals[9]? = some (number x .U8)) :
    Calls.perform p (frame s) (.Return (some (.Copy 9))) =
      .ok {data := frame s, result := some (number x .U8)} := by
  simp only [Calls.perform,frame,h.main,copy here (by simp) (by simp),must,bind,Except.bind]
  rfl

end Makoto.S1.GateRaw
