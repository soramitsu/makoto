import HostMixedReaderReady
import EchoParentListen

/-! Decode the branch on the listener status from the canonical window,
    including its diagnostic strings, failure exit and two calls in the
    successful continuation. Check each actual frame destination. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}

structure Plan where
  copy : Span
  compare : Span
  branch : Span
  failed : FailureSpans
  stats : Span
  mutex : Span
  rest : Raw.Block

def copy : StmtKind := .Let 5 (.Use (.Copy 4))
def compare : StmtKind := .Let 6 (EchoParent.negative 5)
def branch (a : FailureSpans) : StmtKind := .If (.Copy 6) (EchoParent.failure a) []
def create : StmtKind := .Call (some 7) (.Fn 15) [] []
def mutex : StmtKind := .Call (some 8) (.Fn 24) [.Value (.Move 7)] []

def Plan.body (q : Plan) : Raw.Block :=
  ⟨Decision.copy,5,q.copy⟩ :: ⟨Decision.compare,6,q.compare⟩ ::
    ⟨Decision.branch q.failed,7,q.branch⟩ :: ⟨create,11,q.stats⟩ ::
    ⟨Decision.mutex,12,q.mutex⟩ :: q.rest

def decode : Raw.Block → Option Plan
  | ⟨.Let 5 (.Use (.Copy 4)),5,a⟩ ::
    ⟨.Let 6 (.Binary .Lt (.Copy 5) (.Const (.Int "0" .I64))),6,b⟩ ::
    ⟨.If (.Copy 6) [⟨.Call none (.Fn 3) [.Value (.Const (.Bytes xs))] [],8,d⟩,
      ⟨.Call none (.Fn 4) [] [],9,e⟩,⟨.Return (some (.Const (.Int "1" .U8))),10,f⟩] [],7,c⟩ ::
    ⟨.Call (some 7) (.Fn 15) [] [],11,g⟩ ::
    ⟨.Call (some 8) (.Fn 24) [.Value (.Move 7)] [],12,h⟩ :: rest =>
      if xs = EchoParent.diagnostic then some ⟨a,b,c,⟨d,e,f⟩,g,h,rest⟩ else none
  | _ => none

variable {q : Plan}

theorem decoded {code : Raw.Block} (ok : decode code = some q) : code = q.body := by
  unfold decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bytes
  cases ok
  rw [bytes]
  rfl

def field (f : Schema.Func) (i : Nat) (t : Schema.Ty) :=
  f.locals[i]?.any fun decl => decide (decl.ty = t)

def fields (f : Schema.Func) :=
  field f 4 (.Int .I64) && field f 5 (.Int .I64) && field f 6 .Bool &&
    field f 7 (.Refined 2) && decide (f.ret = .Int .U8)

def leaf (p : Schema.Program) (i : Nat) := p.fns[i]?.any fun g => g.body.isNone

def checks (p : Schema.Program) :=
  ready p &&
    (p.fns[10]?.any fun f => fields f && f.body.any fun code => (decode (code.drop 5)).isSome) &&
    (leaf p 27 && leaf p 3 && leaf p 4) &&
    EchoParent.console p 3 EchoParent.textArgs EchoParent.diagnostic &&
    EchoParent.console p 4 [] [10]

structure Shape (p : Schema.Program) (r : Sample obs) (x : Second obs) (q : Plan) : Prop where
  ready : Limit.ready p = true
  fields : Decision.fields r.parent = true
  tail : x.header.tail = q.body
  host : leaf p 27 = true
  text : leaf p 3 = true
  line : leaf p 4 = true
  print : EchoParent.console p 3 EchoParent.textArgs EchoParent.diagnostic = true
  newline : EchoParent.console p 4 [] [10] = true

theorem inspected (h : Ran p req r) (ran : Parsed p r x) (ok : checks p = true) :
    ∃ q, Shape p r x q := by
  simp only [checks,h.shape.caller,Option.any_some,h.parent,ran.tail,Option.isSome_iff_exists,
    Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨pass,fields,q,found⟩,⟨host,text⟩,line⟩,print⟩,newline⟩ := ok
  exact ⟨q,pass,fields,decoded found,host,text,line,print,newline⟩

theorem assigned (shape : typed p f s₀ = true) (decl : field f i t = true)
    (fit : Raw.Full.fits p true 64 t v = true) :
    typed p f (EchoReceive.put s₀ i v) = true := by
  simp only [field,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨d,slot,rfl⟩ := decl
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
  refine ⟨by simpa [EchoReceive.put] using shape.1,fun j w e found loc => ?_⟩
  by_cases same : i = j
  · subst j
    rw [slot] at loc
    cases loc
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    rw [← shape.1] at lt
    simp [EchoReceive.put,lt] at found
    subst w
    exact fit
  exact shape.2 j w e (by simpa [EchoReceive.put,same] using found) loc

#print axioms decoded
#print axioms inspected
#print axioms assigned
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
