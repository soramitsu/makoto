import HostWP

/-! Executable shape of sign_prefix in the released rules v2 Core.
    The host operation is modeled by its declared contract.
    The equations for the four byte slices concern their representation
    and argument order. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive
set_option autoImplicit false

def span : Span := ⟨0,1396,1453⟩
def params : List Param := [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩]
def locals : List LocalDecl := [
  ⟨.Source "key" 0,.Slice (.Int .U8),false,false,⟨0,1324,1334⟩⟩,
  ⟨.Source "message" 0,.Slice (.Int .U8),false,false,⟨0,1336,1350⟩⟩,
  ⟨.Source "domain" 0,.Slice (.Int .U8),false,false,⟨0,1352,1365⟩⟩,
  ⟨.Source "out" 0,.Slice (.Int .U8),false,false,⟨0,1367,1381⟩⟩,
  ⟨.Temp 0,.Int .I64,false,false,span⟩]

def args : List Arg := [
  .Shared ⟨0,[]⟩,.Shared ⟨1,[]⟩,.Value (.Const (.Int "3" .Usize)),
  .Shared ⟨2,[]⟩,.Const 2,.Mut ⟨3,[]⟩]

def kind : StmtKind := .Call (some 4) (.Fn 10) args []
def retKind : StmtKind := .Return (some (.Copy 4))
def body : Raw.Block := [⟨kind,0,span⟩,⟨retKind,1,span⟩]

structure Signature (p : Schema.Program) (f g : Func) : Prop where
  caller : p.fns[7]? = some f
  callee : p.fns[10]? = some g
  params : f.params = HostPrefix.params
  locals : f.locals = HostPrefix.locals
  body : f.body = some HostPrefix.body
  ret : f.ret = .Int .I64
  effects : f.effects = []
  builtin : HostSignatures.accepts .BlsSign g = true
  literal : Constant.bytes p 2 = some [97,117,103]

structure Legal (key message domain out : Host.Bytes) : Prop where
  key : key.length < 2^64
  message : message.length < 2^64
  domain : domain.length < 2^64
  out : out.length < 2^64

def aug : Host.Bytes := [97,117,103]

def values (key message domain out : Host.Bytes) : List Raw.Full.Value :=
  [encode key,encode message,encode domain,encode out]

def actuals (key message domain out : Host.Bytes) : List Actual :=
  [.shared key,.shared message,.scalar .Usize 3,.shared domain,.shared aug,.buffer 3 out]

def site (key message domain out : Host.Bytes) : HostLive.Site :=
  ⟨.BlsSign,4,10,actuals key message domain out,some 3,out⟩

def store (key message domain out : Host.Bytes) : Store :=
  {locals := values key message domain out ++ [empty]}

def frame (key message domain out : Host.Bytes) (b : Raw.Budget) : Calls.State :=
  ⟨⟨7,store key message domain out,[0,1,2],[(3,some ⟨3,[]⟩)],none⟩,Calls.noInput,[],b.depth-1⟩

end Makoto.S1.HostPrefix
