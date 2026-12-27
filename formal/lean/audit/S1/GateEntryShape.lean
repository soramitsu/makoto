import GateBytesResult
import HostParentRun

/-! Check the released entry, the two literal console calls and the
    exact continuation around the already checked draw routine. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def message : List Nat := [110,111,110,122,101,114,111]
def args : List Arg := [.Value (.Const (.Bytes message))]
def zero : StmtKind := .Let 3 (.Use (.Const (.Int "0" .U8)))
def yes (mp : Spans) : Raw.Block := [⟨zero,6,mp 6⟩]
def no (mp : Spans) : Raw.Block := [⟨.Let 3 (.Use (.Const (.Int "1" .U8))),7,mp 7⟩]
def testByte : StmtKind := .Let 2 (.Binary .Ne (.Copy 1) (.Const (.Int "0" .U8)))
def suffix (mp : Spans) : Raw.Block :=
  [⟨.Let 1 (.Use (.Copy 0)),1,mp 1⟩,
   ⟨.Call none (.Fn 3) args [],2,mp 2⟩,
   ⟨.Call none (.Fn 4) [] [],3,mp 3⟩,
   ⟨testByte,4,mp 4⟩,
   ⟨.If (.Copy 2) (yes mp) (no mp),5,mp 5⟩,
   ⟨.Return (some (.Copy 3)),8,mp 8⟩]
def invoke : StmtKind := .Call (some 0) (.Fn 5) [] []
def code (mp : Spans) : Raw.Block := ⟨invoke,0,mp 0⟩ :: suffix mp

private def spans : Raw.Block → Option Spans
  | [⟨.Call (some 0) (.Fn 5) [] [],0,a⟩,
     ⟨.Let 1 (.Use (.Copy 0)),1,b⟩,
     ⟨.Call none (.Fn 3) [.Value (.Const (.Bytes [110,111,110,122,101,114,111]))] [],2,c⟩,
     ⟨.Call none (.Fn 4) [] [],3,d⟩,
     ⟨.Let 2 (.Binary .Ne (.Copy 1) (.Const (.Int "0" .U8))),4,e⟩,
     ⟨.If (.Copy 2) [⟨.Let 3 (.Use (.Const (.Int "0" .U8))),6,g⟩]
       [⟨.Let 3 (.Use (.Const (.Int "1" .U8))),7,h⟩],5,f⟩,
     ⟨.Return (some (.Copy 3)),8,i⟩] => some (fun x => [a,b,c,d,e,f,g,h,i][x]?.getD a)
  | _ => none

private theorem exactBody {xs : Raw.Block} {mp : Spans} (ok : spans xs = some mp) :
    xs = code mp := by
  unfold spans at ok
  split at ok <;> cases ok
  rfl

def blank : Store := ⟨[empty,empty,empty,empty],[],[]⟩
def types : List Schema.Ty := [.Int .U8,.Int .U8,.Bool,.Int .U8]

structure Main (p : Schema.Program) (f h : Func) (mp : Spans) : Prop where
  entry : p.entry = some 6
  main : p.fns[6]? = some h
  body : h.body = some (code mp)
  params : h.params = []
  ret : h.ret = .Int .U8
  effects : h.effects = [.Io,.Rand]
  diverge : h.mayDiverge = true
  pre : h.requires = []
  post : h.ensures = []
  locals : h.locals.map (·.ty) = types
  ordinary : h.locals.all (!·.ghost) = true
  start : Calls.prepare p h [] = some blank
  sig : Calls.signature f = true
  print : Calls.printSite p none 3 args [] = some (.literal message)
  line : Calls.printSite p none 4 [] [] = some (.literal [10])

private def literal (bs : List Nat) : Option Calls.Output → Bool
  | some (.literal xs) => decide (xs = bs)
  | _ => false

private theorem output {bs : List Nat} {o : Option Calls.Output} (ok : literal bs o = true) :
    o = some (.literal bs) := by
  unfold literal at ok
  split at ok <;> try contradiction
  rw [of_decide_eq_true ok]

private def ready (s : Store) : Bool :=
  decide (s.locals = blank.locals) && s.retired.isEmpty && s.tickets.isEmpty

private theorem exactStore {s : Store} (ok : ready s = true) : s = blank := by
  cases s
  simp [ready] at ok
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
  rfl

private def layout (h : Func) : Bool :=
  match (h.locals.map (·.ty) : List Schema.Ty) with
  | [.Int .U8,.Int .U8,.Bool,.Int .U8] => h.locals.all (!·.ghost)
  | _ => false

def checkMain (p : Schema.Program) : Bool :=
  match p.fns[5]?,p.fns[6]? with
  | some f,some h =>
    decide (p.entry = some 6) && (h.body.bind spans).isSome && h.params.isEmpty &&
    decide (h.ret = .Int .U8) && decide (h.effects = [.Io,.Rand]) && h.mayDiverge &&
    h.requires.isEmpty && h.ensures.isEmpty && layout h &&
    (Calls.prepare p h []).any ready && Calls.signature f &&
    literal message (Calls.printSite p none 3 args []) &&
    literal [10] (Calls.printSite p none 4 [] [])
  | _,_ => false

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

theorem shape (d : Typed.Decl p f g sp gp) (ok : checkMain p = true) :
    ∃ h mp, Main p f h mp := by
  unfold checkMain at ok
  rw [d.main] at ok
  cases mh : p.fns[6]? <;> rw [mh] at ok <;> try contradiction
  rename_i h
  have anyTrue : ∀ s : Option Store, s.any ready = true ↔ ∃ t, s = some t ∧ ready t = true := by
    intro s; cases s <;> simp
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isSome_iff_exists,
    Option.bind_eq_some_iff,anyTrue,and_assoc] at ok
  obtain ⟨entry,⟨mp,xs,body,bodyOK⟩,ps,ret,eff,div,pre,post,ls,⟨s,init,store⟩,sig,msg,nl⟩ := ok
  rw [exactBody bodyOK] at body
  rw [exactStore store] at init
  unfold layout at ls
  split at ls <;> try contradiction
  exact ⟨h,mp,entry,mh,body,ps,ret,eff,div,pre,post,by assumption,ls,init,sig,output msg,output nl⟩

end Makoto.S1.GateRaw.Entry
