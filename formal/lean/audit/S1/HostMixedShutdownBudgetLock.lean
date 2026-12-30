import HostMixedShutdownBudgetWindow
import HostCellContinuousPay

/-! At the decoded stats lock, caller credit supplies both
    resource tests of Continuous.inspect. Charging the slowest
    callback is safe even when no lock witness has been selected. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep
open Mutex.Accept

variable {p : Schema.Program} {b : Budget} {t : Tokens} {k n : Nat}
    {v : Mutex.Start} {c : Config Window} {m : Mutex.Accept.WorkerTurn.Mem}
    {cur next : Window} {rest : Spine Window} {stmt : Stmt} {f : Func}
    {request : EchoLock.Request} {d : Continuous.Lock}

theorem record (found : EchoLock.Record.recognized p = true)
    (kind : stmt = ⟨EchoLock.kind,47,stmt.span⟩) :
    ∃ body, plan p {} stmt = .call 13 true false body := by
  obtain ⟨_,_,fp,_,shape⟩ := EchoLock.Record.structural found
  refine ⟨EchoLock.Record.closureCode fp,?_⟩
  rw [kind]
  simp [plan,EchoLock.kind,invoke,shape.root,shape.rootCode]

theorem inspectPaid (paid : Paid p b t (erase machine c))
    (slot : p.fns[7]? = some f) (who : v.ctrl.live.fid = 7)
    (known : EchoLock.Record.recognized p = true)
    (path : Continuous.run p f b n v.ctrl v.data.host = some (c,m))
    (here : c.live.fid = 7)
    (site : c.live.stack = .block cur::rest)
    (read : machine.fetch cur = some (stmt,next))
    (kind : stmt = ⟨EchoLock.kind,47,stmt.span⟩)
    (captured : EchoLock.capture p stmt (Buffer.handles (Buffer.update v c m)) = some request) :
    Continuous.inspect p b n v = some ⟨Buffer.update v c m,request,EchoLock.suspended c next rest⟩ := by
  obtain ⟨_,op⟩ := record known kind
  obtain ⟨credit,depth⟩ := lock paid (window site read) op
  simp only [erase,List.length_map] at credit depth
  simp [Continuous.inspect,slot,who,known,path,site,read,here,credit,depth,captured,guard]

theorem backPaid (hit : Continuous.inspect p b n v = some d)
    (paid : Paid p b t (erase machine d.node.ctrl))
    (charge : k ≤ 23) :
    Paid p b t (erase machine (Continuous.back d k).ctrl) := by
  have h := Continuous.reached hit
  obtain ⟨_,_,_,_,site,read,kind,_,parent⟩ := h.site
  obtain ⟨_,op⟩ := record h.recognized kind
  simp only [Continuous.back,parent]
  exact callback paid site read op (by omega)

#print axioms record
#print axioms inspectPaid
#print axioms backPaid
end Makoto.S1.Raw.EchoBudget
