import HostHeapRecurDescent

/-! An allocation followed by a recursive countdown. Each saved
    caller has its own destination and its own list of retired names.
    The host streams, room, control and data stacks remain explicit. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


structure Header where
  fid : Nat
  primitive : Nat
  test : Span
  split : Span
  allocate : Span
  discard : Span
  subtract : Span
  invoke : Span
  answer : Span
  base : Span

def guardOp : StmtKind := .Let 1 (.Binary .Gt (.Copy 0) (.Const (.Int "0" .Usize)))
def request (i : Nat) : StmtKind := .Call (some 2) (.Fn i) [.Value (.Copy 0)] []
def release : StmtKind := .Drop ⟨2,[]⟩
def dec : StmtKind := .Let 3 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .Usize)))
def args : List Arg := [.Value (.Copy 3)]
def recur (i : Nat) : StmtKind := .Call (some 4) (.Fn i) args []
def leave : StmtKind := .Return (some (.Copy 4))
def zero : StmtKind := .Return (some (.Const (.Int "0" .Usize)))

def Header.body (h : Header) : Block :=
  [⟨request h.primitive,2,h.allocate⟩,⟨release,3,h.discard⟩,⟨dec,4,h.subtract⟩,
    ⟨recur h.fid,5,h.invoke⟩,⟨leave,6,h.answer⟩]
def Header.kind (h : Header) := StmtKind.If (.Copy 1) h.body []
def Header.code (h : Header) : Block :=
  [⟨guardOp,0,h.test⟩,⟨h.kind,1,h.split⟩,⟨zero,7,h.base⟩]
def Header.outer (h : Header) (pc : Nat) : Spine Window := [.block ⟨h.code,pc⟩]
def Header.arm (h : Header) (pc : Nat) := Cont.block ⟨h.body,pc⟩ :: h.outer 2
def Header.atEnd (h : Header) (n : Nat) := if n = 0 then h.outer 2 else h.arm 4

def types := [ty,Ty.Bool,resultTy,ty,ty]

structure Layout (p : Schema.Program) (f : Func) (h : Header) : Prop where
  index : p.fns[h.fid]? = some f
  declared : Calls.declared p f = true
  params : f.params = [⟨0,.Value⟩]
  types : f.locals.map LocalDecl.ty = Recur.types
  ret : f.ret = ty
  code : f.body = some h.code
  ordinary : f.intrinsic = none
  sig : Calls.signature f = true
  input : BoxOracle.inputType p f h.primitive = some ty
  plain : HostReserve.marked p (request h.primitive) = false
  box : HostBox.marked p (request h.primitive) = true
  leaf : Raw.invoke p {} h.primitive false = .next
  claims : Bounded.claims f (num 0) = true

structure Scope where
  frames : List (Raw.Frame Window)
  saved : List Calls.Act
  room : Nat
  dst : Option Nat
  input : Calls.Oracle
  world : Effects.World

def Scope.cfg (s : Scope) (h : Header) (t : Nat) (k : Spine Window) : Config Window :=
  ⟨⟨h.fid,k,false,false⟩,s.frames,t⟩

def Scope.state (s : Scope) (h : Header) (r : Pool) (n : Nat) (flag val arg ret : Full.Value) : State :=
  ⟨⟨⟨h.fid,⟨[num n,flag,val,arg,ret],r.retired,[]⟩,[],[],s.dst⟩,s.input,s.saved,s.room⟩,
    s.world,r.cursor,r.stock⟩

def initial (s : Scope) (h : Header) (r : Pool) (n : Nat) :=
  s.state h r n Full.empty Full.empty Full.empty Full.empty
def tested (s : Scope) (h : Header) (r : Pool) (n : Nat) :=
  s.state h r n (bit (decide (0 < n))) Full.empty Full.empty Full.empty
def allocated (s : Scope) (h : Header) (r : Pool) (n id : Nat) (grant : Bool) :=
  s.state h (r.after grant) n (bit true) (grantValue grant id n) Full.empty Full.empty
def computed (s : Scope) (h : Header) (r : Pool) (i : Nat) :=
  s.state h r (i+1) (bit true) Full.empty (num i) Full.empty
def completed (s : Scope) (h : Header) (r : Pool) : Nat → State
  | 0 => tested s h r 0
  | i+1 => s.state h r (i+1) (bit true) Full.empty (num i) (num 0)

def Scope.push (s : Scope) (h : Header) (r : Pool) (i : Nat) : Scope :=
  ⟨⟨h.fid,h.arm 4,false,false⟩::s.frames,(computed s h r i).calls.live::s.saved,
    s.room-1,some 4,s.input,s.world⟩

def childPool (r : Pool) : Pool := {r with retired := []}
def restored (r u : Pool) : Pool := {u with retired := u.retired ++ r.retired}

def Scope.Valid (s : Scope) (p : Schema.Program) : Prop :=
  s.saved.all (fun a => match p.fns[a.fid]? with
    | some g => Full.typed p g a.store
    | none => false) = true


end Makoto.S1.HostReserve.VC.Recur
