import EchoLockTasks

/-! Read the lock from the released function's loop window, require the
    actual current instruction, and establish the wait and acquisition
    transitions in Raw.step. No assumption of whole-service reachability. -/
namespace Makoto.S1.EchoLock
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Cursor := Raw.Config Raw.Window

/-- Position in the caller is checked in addition to the opcode and
    numbered site. The cursor keeps the actual loop block, not a copy of
    a synthetic lock statement. -/
def window (p : Schema.Program) : Option Raw.Window := do
  let f ← p.fns[7]?
  let code ← f.body
  let loop ← code[3]?
  let .While _ _ _ _ body _ := loop.kind | none
  return ⟨body,16⟩

def locate (p : Schema.Program) : Option (Stmt × Raw.Window) :=
  (window p).bind Raw.machine.fetch

def decode (bytes : List UInt8) : Option Schema.Program := do
  let tree ← Raw.jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (Raw.packQuick bytes))
  Schema.decode tree

theorem decodeExact (bytes : List UInt8) : decode bytes = Raw.decodeAll bytes := by
  simp only [decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]

variable {p : Schema.Program} {stmt : Stmt} {next cur : Raw.Window}
  {s : Frame} {q : Request} {c : Cursor} {k : Raw.Spine Raw.Window}
  {b : Raw.Budget} {bytes : List UInt8}

theorem fromBytes (read : decode bytes = some p) (at' : locate p = some (stmt,next))
    (ok : capture p stmt s = some q) :
    (∀ p', Raw.Represents bytes p' ↔ p' = p) ∧ stmt = ⟨kind,47,stmt.span⟩ ∧
    ∃ f code loop head cond inv dec body flag, p.fns[7]? = some f ∧ f.body = some code ∧
      code[3]? = some loop ∧ loop.kind = .While head cond inv dec body flag ∧
      body[16]? = some stmt ∧ next = ⟨body,17⟩ := by
  rw [decodeExact] at read
  refine ⟨Raw.uniqueAt read,(captured ok).2.1,?_⟩
  unfold locate window at at'
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at at'
  obtain ⟨win,⟨f,index,code,found,loop,here,atLoop⟩,fetch⟩ := at'
  split at atLoop <;> try contradiction
  rename_i head cond inv dec body flag match'
  cases atLoop
  change Raw.advance ⟨body,16⟩ = some (stmt,next) at fetch
  simp only [Raw.advance,Option.map_eq_some_iff,Prod.mk.injEq] at fetch
  obtain ⟨st,slot,rfl,rfl⟩ := fetch
  exact ⟨f,code,loop,head,cond,inv,dec,body,flag,index,found,here,match',slot,rfl⟩

def suspended (c : Cursor) (next : Raw.Window) (k : Raw.Spine Raw.Window) : Cursor :=
  {c with live := {c.live with stack := .block next :: k,waited := false},ticks := c.ticks+1}

def child (parent : Cursor) (code : Raw.Block) : Cursor :=
  ⟨Raw.start Raw.machine 13 code true,parent.live :: parent.saved,parent.ticks⟩

theorem waitOnce (ok : capture p stmt s = some q)
    (top : c.live.stack = .block cur :: k) (found : Raw.machine.fetch cur = some (stmt,next))
    (fresh : c.live.waited = false) (b : Raw.Budget) :
    let paused := Raw.step Raw.machine p b {moreTasks := true} c
    paused = ⟨.wait,.switched,{c with live := {c.live with waited := true}}⟩ ∧
    ∀ a, (Raw.step Raw.machine p b a paused.state).mark ≠ .wait := by
  exact Raw.switchOnce Raw.machine p b _ c cur next stmt k top found
    (by rw [(captured ok).2.1]; rfl) fresh rfl

theorem acquire (ok : capture p stmt s = some q)
    (top : c.live.stack = .block cur :: k) (found : Raw.machine.fetch cur = some (stmt,next))
    (room : c.ticks < b.steps) (depth : c.saved.length+1 < b.depth) :
    ∃ code, Raw.beginAt Raw.machine p 13 = some ⟨Raw.start Raw.machine 13 code,[],0⟩ ∧
      Raw.step Raw.machine p b {} c = ⟨.call,.running,child (suspended c next k) code⟩ := by
  obtain ⟨g,index,_,_,code,body⟩ := callback (captured ok).1
  refine ⟨code,?_,?_⟩
  · simp [Raw.beginAt,index,body]
  · have plan : Raw.plan p {} stmt = .call 13 true false code := by
      rw [(captured ok).2.1]
      simp [kind,Raw.plan,Raw.invoke,index,body]
    have steps : ¬ c.ticks+1 > b.steps := by omega
    simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Bool.and_false,
      Bool.false_eq_true,ite_false,steps,plan,Raw.act,show ¬c.saved.length + 1 ≥ b.depth by omega]
    rfl

end Makoto.S1.EchoLock
