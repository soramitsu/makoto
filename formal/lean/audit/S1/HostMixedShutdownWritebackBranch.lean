import HostMixedShutdownWritebackCount

/-! The short count sets the stop bit then exits the inner loop.
    On exact completion the worker reaches the shift with the
    same frame information, live input and suspended loop credit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open EchoReceive (put putOther)
open EchoWriteback (Entry Counted Slots atSlot)
open Nested.After (fetched)
variable {shift : Func} {start leave : Span}

def shiftAt (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 15)

def lockAt (saved : EchoStart.Saved) (body : EchoStart.Body) (j : Nat) :=
  EchoStart.cursor saved j (body.inside 16)

def Dest (b : Raw.Budget) (p : Schema.Program) (g : Func) (saved : EchoStart.Saved)
    (body : EchoStart.Body) (inner : EchoHandoff.Inner) (j k sent : Nat)
    (view : Watch) (c : Config) (m : Mem) : Prop :=
  alignedService p g b c m = true ∧
  ((sent < k ∧ c = lockAt saved body (j+3) ∧ Credit p b c view.pop) ∨
   (sent = k ∧ c = shiftAt saved body inner (j+1) ∧ Credit p b c view))

theorem Tally.routeWithWrites (source : Nested.After.Source inner start leave)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (entry : Entry s xs n k sent acc) (info : Tally s t k sent acc)
    (ready : alignedService p g b (tested saved body inner j) (data h t w) = true)
    (paid : Credit p b (tested saved body inner j) view) :
    ∃ d out, Writes t out ∧ EchoWriteback.Counted s out xs n k sent acc ∧
      Passage p g b (tested saved body inner j) (data h t w) d (data h out w) ∧
      Dest b p g saved body inner j k sent view d (data h out w) := by
  let arm := EchoWriteback.failure start leave
  obtain ⟨_,branch⟩ := fetched (i := 5) (site := 41)
    (k := .If (.Copy 31) arm []) source rfl
  have test := EchoWriteback.chooseExit g info.flag arm []
  have buf := (info.before 4 (by decide)).trans entry.array
  have used := (info.before 5 (by decide)).trans entry.used
  by_cases short : sent < k
  · rw [decide_eq_true short] at test
    obtain ⟨chosen,left⟩ := paid.line (stack := .block ⟨arm,0⟩ :: Scan.waiting body inner 15)
      (next := view) branch (by decide) ready (EchoReceive.ordinary who rfl test) rfl ⟨rfl,rfl⟩ rfl
    let out := put t 18 (bit true)
    have set := EchoWriteback.assignStep (w := w.world) (rs := w.tape) who info.toSlots
      (by decide : 18 ≤ 32) access.stop
      (show readOperand t (.Const (.Bool true)) = some (bit true,t) from rfl) (EchoReceive.bitLive ..)
    have ok := activeType who ready
    have fit : typed p g out = true := localWrite ok point.stop (Static.hasFits (by rfl) .bit)
    obtain ⟨written,more⟩ := left.regular (pc := 42) (sp := start)
      (k := .Assign ⟨18,[]⟩ (.Const (.Bool true))) rfl (by decide) (during (z := w) who ready ok) set rfl
    obtain ⟨exit,rest⟩ := more.line (pc := 43) (sp := leave) (k := .Break 0)
      (stack := body.inside 16) (next := view.pop) rfl (by decide)
      (during (z := w) who ready fit)
      (EchoReceive.ordinary who rfl (show Raw.Full.perform g out (.Break 0) =
        .ok {data := out} from rfl)) rfl ⟨rfl,rfl⟩ rfl
    refine ⟨lockAt saved body (j+3),out,.set .keep (by decide),
      ⟨info.toSlots.put _ (EchoReceive.bitFree ..),(putOther (by decide : 18 ≠ 4)).trans buf,
        (putOther (by decide : 18 ≠ 5)).trans used,(putOther (by decide : 18 ≠ 23)).trans info.frame,
        (putOther (by decide : 18 ≠ 17)).trans info.total,?_,?_⟩,
      chosen.chain (written.chain exit),during who ready fit,.inl ⟨short,rfl,rest⟩⟩
    · rw [decide_eq_true short]
      exact atSlot info.toSlots (by decide) _
    intro i lt
    exact (putOther (by omega : 18 ≠ i)).trans (info.before i lt)
  rw [decide_eq_false short] at test
  obtain ⟨chosen,left⟩ := paid.line (stack := .block ⟨[],0⟩ :: Scan.waiting body inner 15)
    (next := view) branch (by decide) ready (EchoReceive.ordinary who rfl test) rfl ⟨rfl,rfl⟩ rfl
  obtain ⟨pop,rest⟩ := left.expense (a := {}) (next := view) (d := shiftAt saved body inner (j+1))
    (u := data h t w) rfl (by change (0 : Nat) < 47;decide)
    (during (z := w) who ready (activeType who ready)) rfl ⟨rfl,rfl⟩ rfl
  refine ⟨_,t,.keep,⟨info.toSlots,buf,used,info.frame,info.total,?_,info.before⟩,
    chosen.chain pop,during who ready (activeType who ready),
    .inr ⟨Nat.le_antisymm entry.pending (Nat.le_of_not_lt short),rfl,rest⟩⟩
  rw [decide_eq_false short]
  exact info.running

theorem Tally.route (source : Nested.After.Source inner start leave)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (entry : Entry s xs n k sent acc) (info : Tally s t k sent acc)
    (ready : alignedService p g b (tested saved body inner j) (data h t w) = true)
    (paid : Credit p b (tested saved body inner j) view) :
    ∃ d out, EchoWriteback.Counted s out xs n k sent acc ∧
      Passage p g b (tested saved body inner j) (data h t w) d (data h out w) ∧
      Dest b p g saved body inner j k sent view d (data h out w) := by
  obtain ⟨d,out,_,result⟩ := info.routeWithWrites source point who access entry ready paid
  exact ⟨d,out,result⟩

#print axioms Tally.routeWithWrites
#print axioms Tally.route
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
