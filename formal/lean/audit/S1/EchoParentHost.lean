import EchoParentOps

/-! The calls use the decoded loopback string and scalars in main's
    actual store. Each checked status consumes one admitted reply. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

def loopback : Host.Bytes := [49,50,55,46,48,46,48,46,49]
def listenArgs : List Schema.Arg := [.Const 5,.Value (.Const (.Int "9" .Usize)),
    .Value (.Copy 1),.Value (.Const (.Int "128" .U32))]
def listenOp : StmtKind := .Call (some 4) (.Fn 27) listenArgs []
def listenSite (port : Int) : HostLive.Site := ⟨.Listen,4,27,
  [.shared loopback,.scalar .Usize 9,.scalar .U16 port,.scalar .U32 128],none,[]⟩

def acceptArgs : List Schema.Arg :=
  [.Value (.Copy 5),.Value (.Const (.Int "18446744073709551615" .U64))]
def acceptOp : StmtKind := .Call (some 26) (.Fn 25) acceptArgs []
def acceptSite (listener : Int) : HostLive.Site :=
  ⟨.Accept,26,25,[.scalar .I64 listener,.scalar .U64 18446744073709551615],none,[]⟩

def signature (p : Schema.Program) (f : Func) (i : Nat) (op : HostOp) :=
  p.fns[i]?.any fun g => decide (HostDispatch.metadata g = some op) &&
    HostSignatures.accepts op g && g.effects.all (fun e => f.effects.contains e)
def literal (p : Schema.Program) (f : Func) (a : Schema.Arg) (v : Actual) :=
  decide (readArg p f ⟨[],[],[]⟩ a = some v)

def listenOK (p : Schema.Program) (f : Func) :=
  signature p f 27 .Listen && EchoReceive.localType f 1 (.Int .U16) &&
  resultSlot f 4 && independent f listenArgs 4 none &&
  literal p f (.Const 5) (.shared loopback) &&
  literal p f (.Value (.Const (.Int "9" .Usize))) (.scalar .Usize 9) &&
  literal p f (.Value (.Const (.Int "128" .U32))) (.scalar .U32 128)
def acceptOK (p : Schema.Program) (f : Func) :=
  signature p f 25 .Accept && EchoReceive.localType f 5 (.Int .I64) &&
  resultSlot f 26 && independent f acceptArgs 26 none &&
  literal p f (.Value (.Const (.Int "18446744073709551615" .U64))) (.scalar .U64 18446744073709551615)

theorem listenReady (ok : listenOK p f = true)
    (port : s.locals[1]? = some (number x .U16)) (bound : Data.inRange .U16 x = true)
    (avail : available s 4 = true) (checks : s.tickets = []) :
    prepare p f s listenOp = some (listenSite x) := by
  simp only [listenOK,signature,literal,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨g,found,⟨op,sig⟩,effects⟩,ty⟩,dst⟩,apart⟩,ip⟩,len⟩,queue⟩ := ok
  have host : readArg p f s (.Const 5) = some (.shared loopback) := ip
  have n : readArg p f s (.Value (.Const (.Int "9" .Usize))) = some (.scalar .Usize 9) := len
  have q : readArg p f s (.Value (.Const (.Int "128" .U32))) = some (.scalar .U32 128) := queue
  have args : listenArgs.mapM (readArg p f s) = some (listenSite x).actuals := by
    simp only [listenArgs,List.mapM_cons,host,n,q,EchoReceive.readWord ty port bound p,List.mapM_nil]
    rfl
  have types : (listenSite x).actuals.map Actual.param = HostSignatures.params .Listen := rfl
  have out : selectOutput (listenSite x).actuals = some (none,[]) := rfl
  simp at effects
  simp [prepare,inspect,listenOp,found,op,sig,dst,avail,args,types,out,apart,HostLive.clear,checks,guard]
  rw [if_pos effects]
  rfl

theorem acceptReady (ok : acceptOK p f = true)
    (fd : s.locals[5]? = some (number x .I64)) (bound : Data.inRange .I64 x = true)
    (avail : available s 26 = true) (checks : s.tickets = []) :
    prepare p f s acceptOp = some (acceptSite x) := by
  simp only [acceptOK,signature,literal,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨g,found,⟨op,sig⟩,effects⟩,ty⟩,dst⟩,apart⟩,deadline⟩ := ok
  have time : readArg p f s (.Value (.Const (.Int "18446744073709551615" .U64))) =
      some (.scalar .U64 18446744073709551615) := deadline
  have args : acceptArgs.mapM (readArg p f s) = some (acceptSite x).actuals := by
    simp only [acceptArgs,List.mapM_cons,EchoReceive.readWord ty fd bound p,time,List.mapM_nil]
    rfl
  have types : (acceptSite x).actuals.map Actual.param = HostSignatures.params .Accept := rfl
  have out : selectOutput (acceptSite x).actuals = some (none,[]) := rfl
  simp at effects
  simp [prepare,inspect,acceptOp,found,op,sig,dst,avail,args,types,out,apart,HostLive.clear,checks,guard]
  rw [if_pos effects]
  rfl

def status (rs : Machine.Tape obs) (a : HostLive.Site) := (rs 0 a).val.status

theorem signed (rs : Machine.Tape obs) (a : HostLive.Site) :
    Data.inRange .I64 (status rs a) = true := by
  have v := (rs 0 a).property.1.1
  change -9223372036854775808 ≤ status rs a ∧ status rs a ≤ 9223372036854775807 at v
  simp [Data.inRange,Data.bits,Data.signed]
  omega

theorem hostStep {k : StmtKind} {a : HostLive.Site}
    (who : Caller p f m) (prep : prepare p f s k = some a)
    (fixed : a.slot = none) (none : s.tickets = []) (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p (action m s w rs) k =
      .ok {data := action m (put s a.dst (number (status rs a) .I64)) (Host.charge a.call.op w) (Machine.tail rs)} := by
  have call : Machine.check p (Machine.put m s) k = some (f,a) := by
    simp [Machine.check,Machine.put,who.active,who.fn,prep,Machine.writable,who.views,guard]
  have step : HostLive.step p f k obs s w (rs 0 a).val =
      some (put s a.dst (number (status rs a) .I64),Host.charge a.call.op w) := by
    refine (completed prep).mpr ⟨(rs 0 a).property,?_,rfl⟩
    simp [put,HostLive.write,fixed,none,status,Host.applyReply]
  exact Machine.host call step

#print axioms hostStep
end Makoto.S1.HostLive.StaticFlow.EchoParent
