import HostCellMinimumSend

/-! Require the exact first sender guard, then recompute both
    time bounds from the decoded Core, independently of the tape.
    The sender's pending arguments supply its positive line length. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def header : Raw.Block → Option Header
  | ⟨.Let 4 (.Use (.Const (.Int "0" .Usize))),0,j⟩ ::
    ⟨.While [⟨.Let 5 (.Binary .Lt (.Copy 4) (.Copy 2)),2,l⟩]
      (.Copy 5) inv dec body flag,1,k⟩ :: rest =>
    some ⟨j,k,l,inv,dec,body,flag,rest⟩
  | _ => none

def costs (p : Schema.Program) : Bool :=
  (p.fns[20]?.bind Func.body).any (fun code => cert p 24 10 [.block ⟨code,0⟩]) &&
  p.fns[5]?.any fun g => decide (6 ≤ g.locals.length) &&
    (g.body.bind header).any fun h => cert p 24 10 h.sent

variable {p : Schema.Program} {f frame sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w v a : Start} {t s : Store}
    {q r : Positive.Suspended} {code : Raw.Block} {h : Header}

theorem source (ok : header code = some h) : code = h.code := by
  unfold header at ok
  split at ok <;> try contradiction
  cases ok; rfl

theorem parser (ok : costs p = true)
    (entry : Positive.Entry p w body frame inner code t q)
    (back : Parser.action p q = .next v) :
    37 ≤ v.ctrl.ticks := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  simp only [entry.slot,Option.bind_some,entry.body,Option.any_some] at h
  unfold Parser.action Parser.execute at back
  rw [entry.slot] at back
  simp only [Option.bind_eq_bind,Option.bind_some] at back
  split at back <;> try contradiction
  rename_i c m ran
  cases back
  have checked : cert p 24 10 q.active.ctrl.live.stack = true := by rw [entry.control]; exact h
  have late := lower (c := q.active.ctrl) checked ran
  rw [entry.tick] at late
  exact late

theorem sending (entry : Complete.Entry p w v body inner sender code t s r)
    (width : 6 ≤ sender.locals.length) :
    Input p sender r.active.data.host (Parser.length w) := by
  have args := entry.arguments
  change r.active.data.host.calls.live.store.locals = _ at args
  have id : r.active.data.host.calls.live.fid = 5 := by rw [entry.exactly]; rfl
  refine ⟨by rw [id]; exact entry.slot,entry.views,Nat.pos_of_ne_zero entry.line.nonzero,?_,?_,?_⟩
  · rw [args]; rfl
  · have len : sender.locals.length - 4 = sender.locals.length - 6 + 2 := by omega
    rw [args,len,List.replicate_succ]; rfl
  · have len : sender.locals.length - 4 = sender.locals.length - 6 + 2 := by omega
    rw [args,len,List.replicate_succ,List.replicate_succ]; rfl

theorem senderTime (ok : costs p = true)
    (entry : Complete.Entry p w v body inner sender code t s r)
    (back : Nested.action p r = .next a) :
    v.ctrl.ticks + 21 ≤ a.ctrl.ticks := by
  have bound := (Bool.and_eq_true_iff.mp ok).2
  simp only [entry.slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    entry.body,Option.bind_some,Option.any_eq_true] at bound
  obtain ⟨width,h,matched,enough⟩ := bound
  have start := entry.control
  rw [source matched] at start
  unfold Nested.action Nested.execute at back
  simp only [entry.slot,guard,Option.bind_eq_bind,Option.bind_some] at back
  cases valid : layout r
  · simp [valid] at back
    cases back
  · simp only [valid,if_true,Option.pure_def,Option.bind_some] at back
    split at back <;> try contradiction
    rename_i c m ran
    cases back
    have late := sendCost (sending entry width) start enough (z := c) (u := m) ⟨_,ran⟩
    rw [entry.tick] at late
    exact late

#print axioms source
#print axioms parser
#print axioms sending
#print axioms senderTime
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
