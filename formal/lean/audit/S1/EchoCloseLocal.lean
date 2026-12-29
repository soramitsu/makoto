import HostScalarReady
import EchoAtomicGuard
import EchoFixedStep

namespace Makoto.S1.EchoClose
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def close : StmtKind := .Call (some 33) (.Fn 28) [.Value (.Copy 0)] []
def net (x : Int) : HostLive.Site := ⟨.NetClose,33,28,[.scalar .I64 x],none,[]⟩
def keep (i j : Nat) : StmtKind := .Let j (.Use (.Copy i))
def test : StmtKind := .Let 37 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64)))
def notify : StmtKind := .Call none (.Fn 38) [.Value (.Copy 3)] []
def fetch : StmtKind := .Call (some 35) (.Fn 21)
  [.Shared ⟨2,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] []

def suffix (sp : Nat → Span) : Raw.Block :=
  [⟨close,50,sp 50⟩,⟨keep 33 34,51,sp 51⟩,⟨fetch,52,sp 52⟩,
   ⟨keep 35 36,53,sp 53⟩,⟨test,54,sp 54⟩,⟨.If (.Copy 37) [⟨notify,56,sp 56⟩] [],55,sp 55⟩,
   ⟨.Drop ⟨2,[]⟩,57,sp 57⟩,⟨.Drop ⟨1,[]⟩,58,sp 58⟩,⟨.Return none,59,sp 59⟩]

def spans : Raw.Block → Option (Nat → Span)
  | [⟨.Call (some 33) (.Fn 28) [.Value (.Copy 0)] [],50,a⟩,
     ⟨.Let 34 (.Use (.Copy 33)),51,b⟩,
     ⟨.Call (some 35) (.Fn 21) [.Shared ⟨2,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],52,c⟩,
     ⟨.Let 36 (.Use (.Copy 35)),53,d⟩,
     ⟨.Let 37 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64))),54,e⟩,
     ⟨.If (.Copy 37) [⟨.Call none (.Fn 38) [.Value (.Copy 3)] [],56,h⟩] [],55,g⟩,
     ⟨.Drop ⟨2,[]⟩,57,i⟩,⟨.Drop ⟨1,[]⟩,58,j⟩,⟨.Return none,59,k⟩] =>
    some fun n => [a,b,c,d,e,g,h,i,j,k][n-50]?.getD a
  | _ => none

def fields : List (Nat × Schema.Ty) :=
  [(0,.Int .I64),(3,.Int .U64),(33,.Int .I64),(34,.Int .I64),
   (35,.Int .U64),(36,.Int .U64),(37,.Bool)]

def layout (p : Schema.Program) (f : Func) : Bool :=
  EchoShared.localTypes f fields &&
  resultSlot f 33 && FixedSlots.stable p f close &&
  (p.fns[28]?).any fun g => decide (HostDispatch.metadata g = some .NetClose) &&
    HostSignatures.accepts .NetClose g && g.effects.all fun e => f.effects.contains e

structure Start (p : Schema.Program) (f : Func) (s : Store) (socket parent : Int) : Prop where
  good : typed p f s = true
  socketAt : s.locals[0]? = some (number socket .I64)
  parentAt : s.locals[3]? = some (EchoCounter.word parent)
  open33 : available s 33 = true
  tickets : clear s 33 none = true
  free : ∀ j, 34 ≤ j → j ≤ 37 → EchoCounter.writable s j

variable {p : Schema.Program} {f : Func} {s : Store} {socket parent : Int}
  {i j : Nat} {x : Int} {v : Full.Value} {ty : Schema.Ty}

theorem field (ok : layout p f = true) (mem : (i,ty) ∈ fields) :
    ∃ d, f.locals[i]? = some d ∧ d.ghost = false ∧ d.ty = ty := by
  have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  simpa only [Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] using
    List.all_eq_true.mp good (i,ty) mem

theorem prepared (ok : layout p f = true) (start : Start p f s socket parent) :
    prepare p f s close = some (net socket) := by
  obtain ⟨d,decl,ghost,ty⟩ := field ok (i := 0) (ty := .Int .I64) (by decide)
  have ready : RandomReady.scalar f (ScalarReady.snapshot s) .I64 (.Copy 0) = true := by
    simp [RandomReady.scalar,ScalarReady.snapshot,Static.St.ready,Static.St.isWhole,
      List.getElem?_map,start.socketAt,decl,ty,ghost,number,Value.live,Value.every,filled]
  obtain ⟨z,read⟩ := RandomReady.scalarReady (ScalarReady.snapshotModels start.good) ready
  obtain ⟨_,o,eq,_,h⟩ := readScalar read
  cases eq
  rcases h with bad | ⟨j,same,atSlot⟩
  · contradiction
  cases same
  have found := atSlot.1
  rw [start.socketAt] at found
  simp only [number,Option.some.injEq,Value.node.injEq,Kind.number.injEq] at found
  cases found.1.1
  simp only [layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,dst⟩,_⟩,g,idx,⟨kind,signature⟩,grants⟩ := ok
  simp only [prepare,inspect,close,idx,Option.bind_eq_bind,Option.bind_some,kind,
    signature,grants,dst,start.open33,List.mapM_cons,read,List.mapM_nil]
  simp [selectOutput,Actual.output,start.tickets,guard]
  rfl

theorem typedPut (shape : typed p f s = true) (ok : layout p f = true)
    (mem : (i,ty) ∈ fields) (fit : fits p true 64 ty v = true) :
    typed p f (EchoCounter.put s i v) = true := by
  obtain ⟨d,decl,_,eq⟩ := field ok mem
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
  refine ⟨by simpa [EchoCounter.put] using shape.1,fun j w e found loc => ?_⟩
  by_cases h : i = j
  · subst j
    rw [decl] at loc
    cases loc
    have lt := (List.getElem?_eq_some_iff.mp decl).choose
    rw [← shape.1] at lt
    simp [EchoCounter.put,lt] at found
    subst w
    rw [eq]
    exact fit
  · exact shape.2 j w e (by simpa [EchoCounter.put,h] using found) loc

theorem stored (f : Func) (new : EchoCounter.writable s j) (here : s.locals[i]? = some v)
    (live : v.live = true) (free : v.owners = []) :
    Calls.inside f s (keep i j) = .ok {data := EchoCounter.put s j v} := by
  have read : compute s (.Use (.Copy i)) = .ok (v,s) := by
    rw [compute,EchoCounter.copied here live free]
    rfl
  have set := (EchoCounter.installed new live).1
  change perform f s (.Let j (.Use (.Copy i))) = _
  rw [perform,read]
  change (do return {data := ← must (Full.assign s ⟨j,[]⟩ v)} : X Change) = _
  rw [set]
  rfl

#print axioms prepared
#print axioms typedPut
end Makoto.S1.EchoClose
