import EchoLockTrace

/-! Precise statement shapes of the two callbacks, independently of
    source locations. Both counters use the same saturating block. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev Spans := Nat → Span
abbrev Block := Raw.Block
abbrev limit := "18446744073709551615"
abbrev top := StatsRefinement.maximum layout
abbrev word (x : Int) := Raw.Full.number x .U64
abbrev Word (x : Int) := Raw.Data.inRange .U64 x = true
abbrev inc := StatsRefinement.saturate layout
abbrev sent := StatsRefinement.capSent layout
abbrev known (p : Schema.Program) := StatsRefinement.recognize p 2 = some layout

def callKind : StmtKind :=
  .Call none (.Fn 16) [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)] []

def closureCode (sp : Spans) : Block :=
  [⟨callKind,0,sp 0⟩,⟨.Return none,1,sp 1⟩]

def loadKind (dst field : Nat) : StmtKind := .Let dst (.Load ⟨0,[.Field field]⟩)
def copyKind (dst src : Nat) : StmtKind := .Let dst (.Use (.Copy src))
def leKind (dst a b : Nat) : StmtKind := .Let dst (.Binary .Le (.Copy a) (.Copy b))
def subKind (dst arg : Nat) : StmtKind := .Let dst (.Binary .Sub (.Const (.Int limit .U64)) (.Copy arg))
def addKind (dst a b : Nat) : StmtKind := .Let dst (.Binary .Add (.Copy a) (.Copy b))
def maxKind (dst : Nat) : StmtKind := .Let dst (.Use (.Const (.Int limit .U64)))
def writeKind (field src : Nat) : StmtKind := .Assign ⟨0,[.Field field]⟩ (.Copy src)

def counter (sp : Spans) (i a field arg : Nat) : Block :=
  [⟨loadKind a field,i,sp i⟩,
   ⟨subKind (a+1) arg,i+1,sp (i+1)⟩,
   ⟨leKind (a+2) a (a+1),i+2,sp (i+2)⟩,
   ⟨.If (.Copy (a+2))
      [⟨loadKind (a+4) field,i+4,sp (i+4)⟩,⟨addKind (a+3) (a+4) arg,i+5,sp (i+5)⟩]
      [⟨maxKind (a+3),i+6,sp (i+6)⟩],i+3,sp (i+3)⟩,
   ⟨copyKind (a+5) (a+3),i+7,sp (i+7)⟩]

def clamp (sp : Spans) : Block :=
  [⟨leKind 15 14 8,16,sp 16⟩,
   ⟨.If (.Copy 15) [⟨copyKind 16 14,18,sp 18⟩] [⟨copyKind 16 8,19,sp 19⟩],17,sp 17⟩,
   ⟨copyKind 17 16,20,sp 20⟩]

def writes (sp : Spans) : Block :=
  [⟨writeKind 0 8,21,sp 21⟩,⟨writeKind 1 17,22,sp 22⟩]

def prefixCode (sp : Spans) : Block :=
  counter sp 0 3 0 1 ++ counter sp 8 9 1 2 ++ clamp sp ++ writes sp

def code (sp : Spans) : Block := prefixCode sp ++ [⟨.Return none,23,sp 23⟩]

def parameterTypes : List Schema.Ty := [.Refined 2,.Int .U64,.Int .U64]
def types : List Schema.Ty :=
  parameterTypes ++ [.Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64,.Int .U64,
    .Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64,.Int .U64,.Bool,.Int .U64,.Int .U64]

structure Shape (p : Schema.Program) (f g : Func) (fp gp : Spans) : Prop where
  stats : known p
  root : p.fns[13]? = some f
  rootCode : f.body = some (closureCode fp)
  rootParams : f.params = [⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.Ref⟩]
  rootTypes : f.locals.map (·.ty) = parameterTypes
  rootRet : f.ret = .Unit
  ghosts : f.locals.all (!·.ghost) = true
  helper : p.fns[16]? = some g
  helperCode : g.body = some (code gp)
  params : g.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩]
  locals : g.locals.map (·.ty) = types
  ret : g.ret = .Unit
  sig : Calls.signature g = true

def initial (r s x y : Int) : Store :=
  ⟨[stats r s,word x,word y] ++ List.replicate 15 empty,[],[]⟩

def recValue (r s x y : Int) : V :=
  let received := min (r+x) top
  stats received (min (s+y) received)

def direct : StmtKind → Prop
  | .Let .. | .Assign .. => True
  | _ => False

/-- Concrete local effects in instruction order. The step bound charges
    the extra block pop after a selected branch as well as the test. -/
inductive Exec (p : Schema.Program) (g : Func) : Block → Store → Store → Nat → Prop
  | atom {s t : Store} {stmt : Stmt} (simple : direct stmt.kind)
      (did : Calls.inside g s stmt.kind = .ok {data := t}) (typed : Raw.Full.typed p g t = true) :
      Exec p g [stmt] s t 1
  | branch {s t : Store} {i n : Nat} {sp : Span} {test : Operand} {yes no : Block} {b : Bool}
      (did : Calls.inside g s (.If test yes no) = .ok {data := s,advice := {condition := b}})
      (typed : Raw.Full.typed p g s = true)
      (body : Exec p g (if b then yes else no) s t n) :
      Exec p g [⟨.If test yes no,i,sp⟩] s t (n+2)
  | append {s t u : Store} {left right : Block} {n m : Nat} (first : Exec p g left s t n)
      (last : Exec p g right t u m) : Exec p g (left ++ right) s u (n+m)
  | pad {s t : Store} {code : Block} {n m : Nat} (before : Exec p g code s t n)
      (le : n ≤ m) : Exec p g code s t m

structure Local (p : Schema.Program) (g : Func) : Prop where
  stats : known p
  params : g.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩]
  locals : g.locals.map (·.ty) = types

theorem Shape.localDecl {p : Schema.Program} {f g : Func} {fp gp : Spans} (h : Shape p f g fp gp) :
    Local p g := ⟨h.stats,h.params,h.locals⟩

structure Good (p : Schema.Program) (g : Func) (s : Store) : Prop where
  typed : Raw.Full.typed p g s = true
  free : ∀ (i : Nat) (v : V), s.locals[i]? = some v → v.owners = []
  retired : s.retired = []

end Makoto.S1.EchoLock.Record
