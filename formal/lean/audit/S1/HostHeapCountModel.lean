import HostHeapBoundedPackage

/-! A countdown loop in decoded Core. Keep every source span and site,
    including the loop metadata and the declaration of the actual
    allocator. The loop counter, guard, option and difference occupy
    four consecutive slots after the argument. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Header where
  primitive : Nat
  initial : Span
  enter : Span
  compare : Span
  allocate : Span
  discard : Span
  subtract : Span
  update : Span
  leave : Span
  inv : List Clause
  dec : List Schema.Spec
  unroll : Bool

def copy : StmtKind := .Let 1 (.Use (.Copy 0))
def guardOp : StmtKind := .Let 2 (.Binary .Gt (.Copy 1) (.Const (.Int "0" .Usize)))
def request (i : Nat) : StmtKind := .Call (some 3) (.Fn i) [.Value (.Copy 1)] []
def release : StmtKind := .Drop ⟨3,[]⟩
def dec : StmtKind := .Let 4 (.Binary .Sub (.Copy 1) (.Const (.Int "1" .Usize)))
def save : StmtKind := .Assign ⟨1,[]⟩ (.Copy 4)
def leave : StmtKind := .Return (some (.Copy 1))

def Header.head (h : Header) : Block := [⟨guardOp,2,h.compare⟩]
def Header.body (h : Header) : Block :=
  [⟨request h.primitive,3,h.allocate⟩,⟨release,4,h.discard⟩,⟨Count.dec,5,h.subtract⟩,⟨save,6,h.update⟩]
def Header.loop (h : Header) : Raw.Loop := ⟨1,h.head,.Copy 2,h.inv,h.dec,h.body⟩
def Header.kind (h : Header) := StmtKind.While h.head (.Copy 2) h.inv h.dec h.body h.unroll
def Header.code (h : Header) : Block :=
  [⟨copy,0,h.initial⟩,⟨h.kind,1,h.enter⟩,⟨Count.leave,7,h.leave⟩]

def ty := Ty.Int .Usize
def resultTy := Ty.Option (.Box ty)
def types := [ty,ty,Ty.Bool,resultTy,ty]
def num (n : Nat) := number n .Usize

structure Layout (p : Schema.Program) (f : Func) (h : Header) : Prop where
  declared : Calls.declared p f = true
  params : f.params = [⟨0,.Value⟩]
  types : f.locals.map LocalDecl.ty = Count.types
  writable : Calls.writable f 1 = true
  ret : f.ret = ty
  code : f.body = some h.code
  input : BoxOracle.inputType p f h.primitive = some ty
  plain : HostReserve.marked p (request h.primitive) = false
  box : HostBox.marked p (request h.primitive) = true
  leaf : Raw.invoke p {} h.primitive false = .next
  claims : Bounded.claims f (num 0) = true

structure Context where
  fid : Nat
  value : Nat
  world : Effects.World
  input : Calls.Oracle

structure Pool where
  cursor : Nat
  stock : List Nat
  retired : List Nat

def Context.state (e : Context) (r : Pool) (counter flag value tmp : Full.Value) : State :=
  ⟨⟨⟨e.fid,⟨[num e.value,counter,flag,value,tmp],r.retired,[]⟩,[],[],none⟩,e.input,[],0⟩,
    e.world,r.cursor,r.stock⟩

def temp (fresh : Bool) (i : Nat) := if fresh then Full.empty else num i

def starting (e : Context) (r : Pool) (fresh : Bool) (i : Nat) :=
  e.state r (num i) (if fresh then Full.empty else bit true) Full.empty (temp fresh i)

def tested (e : Context) (r : Pool) (fresh : Bool) (i : Nat) :=
  e.state r (num i) (bit (decide (0 < i))) Full.empty (temp fresh i)

def grantValue (grant : Bool) (id i : Nat) : Full.Value :=
  if grant then .node .some [boxed id (num i)] else .node .none []

def Pool.after (r : Pool) (grant : Bool) : Pool :=
  ⟨r.cursor+1,if grant then r.stock.tail else r.stock,r.retired⟩

def Pool.done (r : Pool) (id : Nat) (grant : Bool) : Pool :=
  {r.after grant with retired := if grant then id::r.retired else r.retired}

def allocated (e : Context) (r : Pool) (fresh : Bool) (i id : Nat) (grant : Bool) :=
  e.state (r.after grant) (num i) (bit true) (grantValue grant id i) (temp fresh i)

def emptied (e : Context) (r : Pool) (fresh : Bool) (i : Nat) :=
  e.state r (num i) (bit true) Full.empty (temp fresh i)

def computed (e : Context) (r : Pool) (i : Nat) :=
  e.state r (num (i+1)) (bit true) Full.empty (num i)

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {r : Pool}
  {i : Nat} {fresh : Bool} {x y z v : Full.Value}

structure Active (p : Schema.Program) (f : Func) (h : Header) (e : Context)
    : Prop extends Layout p f h where
  index : p.fns[e.fid]? = some f
  bound : e.value < 2^64

theorem fitsNum (bound : i < 2^64) : fits p true 64 ty (num i) = true := by
  simp [num,number,ty,fits,Data.inRange,Data.bits,Data.signed]
  omega

theorem shape (ok : Active p f h e)
    (counter : fits p true 64 ty x = true)
    (flag : fits p true 64 .Bool y = true)
    (val : fits p true 64 resultTy v = true)
    (tmp : fits p true 64 ty z = true) :
    Calls.shape p (e.state r x y v z).calls = true := by
  have len := congrArg List.length ok.types
  simp only [List.length_map,types,List.length_cons,List.length_nil] at len
  have zip : ∀ (vs : List Full.Value) (ds : List LocalDecl),
      ((vs.zip ds).all fun (v,d) => fits p true 64 d.ty v) =
      ((vs.zip (ds.map LocalDecl.ty)).all fun (v,t) => fits p true 64 t v) := by
    intro vs
    induction vs with
    | nil => intro ds; rfl
    | cons v vs ih =>
      intro ds
      cases ds with
      | nil => rfl
      | cons d ds => simp [ih]
  simp only [Calls.shape,Context.state,Calls.State.acts,List.all_cons,List.all_nil,
    ok.index,Full.typed,zip,ok.types,types,List.zip_cons_cons,List.zip_nil_left,
    List.length_cons,List.length_nil,len,counter,flag,val,tmp,fitsNum ok.bound]
  rfl

#print axioms fitsNum
#print axioms shape

end Makoto.S1.HostReserve.VC.Count
