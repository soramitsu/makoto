import HostCellUnwrapPath

/-! Construct successful control paths for a checked optional
    handle in either branch, independently of the value of the
    handle and the host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget}
    {u : Node obs} {k : Tasks.Kind} {code : Raw.Block} {pc n : Nat}
    {a d r loc last : Span}

def frame (code : Raw.Block) (pc n : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨code,pc⟩],false,false⟩,[],n⟩

def arm (code : Raw.Block) (pc n : Nat) (xs : Raw.Block) (i : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,[.block ⟨xs,i⟩,.block ⟨code,pc+1⟩],false,false⟩,[],n⟩

def chooseAt : Tasks.Kind → Nat | .mutex => 14 | .atomic => 20

def moveAt : Tasks.Kind → Nat | .mutex => 17 | .atomic => 24

def move (k : Tasks.Kind) : StmtKind :=
  .Let (optionSlot k + 3) (.Use (.Move (optionSlot k + 1)))

structure Layout (k : Tasks.Kind) (code : Raw.Block) (pc : Nat) (a d r loc last : Span) :
    Prop where
  test : code[pc]? = some ⟨matchKind k a d r,chooseAt k,loc⟩
  finish : code[pc+1]? = some ⟨move k,moveAt k,last⟩

structure Loaded (p : Schema.Program) (u : Node obs) : Prop where
  source : ∃ f, p.fns[10]? = some f ∧ p.entry = some 10 ∧
    EchoShared.entryTypes f = true ∧ EchoShared.declarations p = true
  fid : u.data.host.calls.live.fid = 10
  clear : u.data.host.calls.saved = [] ∧ u.data.host.calls.live.views = [] ∧
    u.data.host.calls.live.back = [] ∧ (store u).tickets = []
  shape : Calls.shape p u.data.host.calls = true

theorem fired (mark : Raw.Mark) {op : EchoShared.Op} {advice : Raw.Advice} {result : Raw.Config Raw.Window}
    {stmt : Schema.Stmt} (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (read : code[pc]? = some stmt) (kind : EchoShared.instruction stmt = some op)
    (room : n < b.steps)
    (step : Raw.step Raw.machine p b advice (frame code pc n) = ⟨mark,.running,result⟩) :
    advance p b u op advice = some result := by
  obtain ⟨f,slot,entry,types,decl⟩ := ok.source
  obtain ⟨saved,views,back,tickets⟩ := ok.clear
  have fetch : Raw.machine.fetch ⟨code,pc⟩ = some (stmt,⟨code,pc+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  have time : spent Raw.machine b (frame code pc n) = false := by
    simp [spent,frame,Raw.machine,Raw.advance,read,Nat.not_le.mpr room]
  simp only [advance,slot,entry,types,decl,ctrl,ok.fid,saved,views,back,tickets,ok.shape,
    time,step,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  unfold frame
  simp [fetch,kind,guard]

theorem splitAt (ok : Loaded p u) (ctrl : u.ctrl = frame code pc n)
    (sites : Layout k code pc a d r loc last) (room : n < b.steps) (grant : Bool) :
    advance p b u (switchOp k) (pick grant) =
      some (arm code pc (n+1) (if grant then yesBody k a else noBody k d r) 0) := by
  apply fired .enter ok ctrl sites.test (by cases k <;> rfl) room
  have enough : ¬ (n+1 > b.steps) := by omega
  simp only [Raw.step,frame,Raw.dispatch,Raw.machine,Raw.advance,sites.test,Option.map_some,
    Raw.fetch,Raw.locking,matchKind,Bool.false_and,Bool.false_eq_true,ite_false,enough,Raw.plan]
  cases grant <;> rfl

#print axioms fired
#print axioms splitAt
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
