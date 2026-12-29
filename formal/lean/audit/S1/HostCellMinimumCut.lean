import HostCellMinimumParser

/-! Count both mandatory loop visits on the worker's one clock.
    A returned sender leaves at most two ticks for the update.
    In particular the released allowance cannot execute the shift. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


open Positive (prefixBytes)

def guardCost (p : Schema.Program) : Bool :=
  p.fns[20]?.any fun frame => decide (7 ≤ frame.locals.length) &&
    (frame.body.bind Frame.shape).any fun h => cert p 24 6 h.visit

variable {p : Schema.Program} {f frame sender : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {w v a : Start} {t s : Store}
    {q r : Positive.Suspended} {code : Raw.Block} {bs : List UInt8} {chain : Chain}

theorem loaded (entry : Positive.Entry p w body frame inner code t q)
    (width : 7 ≤ frame.locals.length) (hit : 10 ∈ prefixBytes w) :
    Frame.Initial p frame q.active.data.host (prefixBytes w) := by
  refine ⟨by rw [entry.running]; exact entry.slot,entry.views,List.length_pos_of_mem hit,
    entry.arguments.1,entry.arguments.2,?_⟩
  intro i lo hi
  rw [entry.exactly]
  change (EchoFrameInput.args _ 4096 ++ List.replicate (frame.locals.length - 2)
      Raw.Full.empty)[i]? = _
  rw [List.getElem?_append_right (by exact lo)]
  change (List.replicate (frame.locals.length - 2) Raw.Full.empty)[i-2]? = _
  simp [show i-2 < frame.locals.length - 2 by omega]

theorem frameTime (ok : guardCost p = true)
    (entry : Positive.Entry p w body frame inner code t q)
    (hit : 10 ∈ prefixBytes w) (back : Parser.action p q = .next v) :
    41 ≤ v.ctrl.ticks := by
  simp only [guardCost,entry.slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    entry.body,Option.bind_some,Option.any_eq_true] at ok
  obtain ⟨width,h,matched,enough⟩ := ok
  have start := entry.control
  rw [Frame.source matched] at start
  unfold Parser.action Parser.execute at back
  rw [entry.slot] at back
  simp only [Option.bind_eq_bind,Option.bind_some] at back
  split at back <;> try contradiction
  rename_i c m ran
  cases back
  have late := Frame.frameCost (loaded entry width hit) start enough (z := c) (u := m) ⟨_,ran⟩
  rw [entry.tick] at late
  exact late

theorem returned (basic : costs p = true) (ok : guardCost p = true)
    (entry : Positive.Entry p w body frame inner code t q) (hit : 10 ∈ prefixBytes w)
    (call : Complete.SentTo p f sender w body inner t q r)
    (back : Nested.action p r = .next a) : 62 ≤ a.ctrl.ticks := by
  obtain ⟨_,_,_,v,_,_,_,frameReturned,_,_,send⟩ := call
  have first := frameTime ok entry hit frameReturned
  have second := senderTime basic send back
  omega

def End (p : Schema.Program) (r : Positive.Suspended) :=
  After.action p r = .fault .limit ∧
  ((Nested.action p r = .fault .limit ∧
    ∃ c m, Nested.execute p r = some (.limit c m) ∧ c.ticks = 64 ∧
      spent Raw.machine root.budget c = true) ∨
   ∃ a c m, Nested.action p r = .next a ∧ 62 ≤ a.ctrl.ticks ∧ a.ctrl.ticks ≤ 64 ∧
     After.execute p a = some (.cutoff c m) ∧ c.ticks = 64 ∧
     spent Raw.machine root.budget c = true ∧ Stable a.data.host m ∧
     place Raw.machine c.live.stack = 36 + (64 - a.ctrl.ticks) ∧
     36 ≤ place Raw.machine c.live.stack ∧ place Raw.machine c.live.stack ≤ 38)

theorem cutoff (basic : costs p = true) (ok : guardCost p = true)
    (entry : Positive.Entry p w body frame inner code t q) (hit : 10 ∈ prefixBytes w)
    (call : Complete.SentTo p f sender w body inner t q r)
    (reached : Reached p sender body inner w q r) :
    End p r := by
  rcases reached with ⟨fault,stop,rest⟩|
    ⟨v,y,j,l,base,b,fuel,z,s,mid,sent,record,d,e,_,start,_,_,_,_,_,within,_,_,_,result⟩
  · exact ⟨stop,.inl ⟨fault,rest⟩⟩
  have late := returned basic ok entry hit call start
  rcases result with ⟨c,m,ran,halt,_,stop⟩|⟨a',_,_,_,time,charge,_⟩
  · have site : place Raw.machine c.live.stack = 36 + (64 - y.ctrl.ticks) := halt.exactSite
    exact ⟨stop,.inr ⟨y,c,m,start,late,within,ran,halt.endTick,halt.spentNow,halt.stable,
      site,by omega,by omega⟩⟩
  · unfold cost at charge
    split at charge <;> omega

#print axioms loaded
#print axioms frameTime
#print axioms returned
#print axioms cutoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
