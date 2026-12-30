import HostMixedShutdownWritebackStep

/-! Charge the actual five worker writes after send_all.
    The copy and conversion use the number sent, including zero. -/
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

/-- Every local replacement on the writeback path lies outside the
    caller's receive descriptor, receive counters and reserved close slots. -/
inductive Writes (s : Store) : Store → Prop
  | keep : Writes s s
  | set {t : Store} {i : Nat} {v : Raw.Full.Value}
      (prior : Writes s t) (slot : i = 4 ∨ i = 5 ∨ 17 ≤ i ∧ i ≤ 32) : Writes s (put t i v)

structure Tally (s t : Store) (k sent acc : Nat) : Prop extends Slots t where
  frame : t.locals[23]? = some (number k .Usize)
  total : t.locals[17]? = some (number (acc+sent : Nat) .U64)
  running : t.locals[18]? = some (bit false)
  flag : t.locals[31]? = some (bit (decide (sent < k)))
  before : ∀ i, i < 17 → t.locals[i]? = s.locals[i]?

def tested (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 14)

theorem countWithWrites (source : Nested.After.Source inner start leave)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (types : writeTypes p = true) (entry : Entry s xs n k sent acc)
    (ready : alignedService p g b (returned saved body inner j) (data h s w) = true)
    (paid : Credit p b (returned saved body inner j) view) :
    ∃ t, Writes s t ∧ Tally s t k sent acc ∧
      Passage p g b (returned saved body inner j) (data h s w)
        (tested saved body inner (j+5)) (data h t w) ∧
      alignedService p g b (tested saved body inner (j+5)) (data h t w) = true ∧
      Credit p b (tested saved body inner (j+5)) view := by
  have := entry.bound
  have := entry.inside
  have := entry.pending
  obtain ⟨_,copy⟩ := fetched (i := 0) (site := 36) (k := .Let 28 (.Use (.Copy 27))) source rfl
  obtain ⟨_,widen⟩ := fetched (i := 1) (site := 37)
    (k := .Let 29 (.Cast (.Copy 28) .U64 false)) source rfl
  obtain ⟨_,add⟩ := fetched (i := 2) (site := 38) (k := .Let 30 EchoWriteback.addition) source rfl
  obtain ⟨_,set⟩ := fetched (i := 3) (site := 39) (k := .Assign ⟨17,[]⟩ (.Copy 30)) source rfl
  obtain ⟨_,less⟩ := fetched (i := 4) (site := 40) (k := .Let 31 EchoWriteback.short) source rfl
  simp only [writeTypes,who.fn,Option.any_some,Bool.and_eq_true] at types
  obtain ⟨⟨⟨⟨⟨_,l28⟩,l29⟩,l30⟩,l31⟩,_⟩ := types
  let c := put s 28 (number sent .Usize)
  let d := put c 29 (number sent .U64)
  let e := put d 30 (number (acc+sent : Nat) .U64)
  let updated := put e 17 (number (acc+sent : Nat) .U64)
  let test := put updated 31 (bit (decide (sent < k)))
  have hc : Slots c := entry.toSlots.put _ (EchoReceive.numberFree ..)
  have hd : Slots d := hc.put _ (EchoReceive.numberFree ..)
  have he : Slots e := hd.put _ (EchoReceive.numberFree ..)
  have hu : Slots updated := he.put _ (EchoReceive.numberFree ..)
  have at28 : c.locals[28]? = some (number sent .Usize) := atSlot entry.toSlots (by decide) _
  have at29 : d.locals[29]? = some (number sent .U64) := atSlot hc (by decide) _
  have at30 : e.locals[30]? = some (number (acc+sent : Nat) .U64) := atSlot hd (by decide) _
  have old : d.locals[17]? = some (number acc .U64) := by
    simpa [d,c,put] using entry.previous
  have at28u : updated.locals[28]? = some (number sent .Usize) := by
    simpa [updated,e,d,put] using at28
  have at23u : updated.locals[23]? = some (number k .Usize) := by
    simpa [updated,e,d,c,put] using entry.frame
  have tc : typed p g c = true := localWrite (activeType who ready) l28
    (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  have word {x : Nat} (inside : x ≤ 4096) : fits p true 64 (.Int .U64) (number x .U64) = true :=
    Static.hasFits (by rfl) (.number (EchoReceive.extent inside))
  have td : typed p g d = true := localWrite tc l29 (word (by omega))
  have te : typed p g e = true := localWrite td l30 (word (by omega))
  have tu : typed p g updated = true := localWrite te point.acc (word (by omega))
  have tt : typed p g test = true := localWrite tu l31 (Static.hasFits (by rfl) .bit)
  obtain ⟨first,a⟩ := paid.regular copy (by decide) ready
    (EchoReceive.ordinary who rfl (EchoWriteback.copied g entry.toSlots entry.result)) rfl
  obtain ⟨second,l⟩ := a.regular widen (by decide) (during (z := w) who ready tc)
    (EchoReceive.ordinary who rfl (EchoWriteback.widen g hc at28 (by omega))) rfl
  obtain ⟨third,r⟩ := l.regular add (by decide) (during (z := w) who ready td)
    (EchoReceive.ordinary who rfl (EchoWriteback.increase g hd old at29 (by omega))) rfl
  obtain ⟨fourth,y⟩ := r.regular set (by decide) (during (z := w) who ready te)
    (EchoWriteback.assignStep who he (by decide : 17 ≤ 32) access.total
      (EchoReceive.copy at30 (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)) (EchoReceive.numberLive ..)) rfl
  obtain ⟨fifth,z⟩ := y.regular less (by decide) (during (z := w) who ready tu)
    (EchoReceive.ordinary who rfl (EchoWriteback.less g hu at28u at23u)) rfl
  have edits : Writes s test :=
    .set (.set (.set (.set (.set .keep (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨test,edits,⟨hu.put _ (EchoReceive.bitFree ..),(putOther (by decide : 31 ≠ 23)).trans at23u,
    (putOther (by decide : 31 ≠ 17)).trans (atSlot he (by decide) _),?_,atSlot hu (by decide) _,?_⟩,
    first.chain (second.chain (third.chain (fourth.chain fifth))),during who ready tt,z⟩
  · simpa [test,updated,e,d,c,put] using entry.running
  intro i lt
  simp only [test,updated,e,d,c,put,List.getElem?_set_ne (by omega : 31 ≠ i),
    List.getElem?_set_ne (by omega : 17 ≠ i),List.getElem?_set_ne (by omega : 30 ≠ i),
    List.getElem?_set_ne (by omega : 29 ≠ i),List.getElem?_set_ne (by omega : 28 ≠ i)]

theorem count (source : Nested.After.Source inner start leave)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (types : writeTypes p = true) (entry : Entry s xs n k sent acc)
    (ready : alignedService p g b (returned saved body inner j) (data h s w) = true)
    (paid : Credit p b (returned saved body inner j) view) :
    ∃ t, Tally s t k sent acc ∧
      Passage p g b (returned saved body inner j) (data h s w)
        (tested saved body inner (j+5)) (data h t w) ∧
      alignedService p g b (tested saved body inner (j+5)) (data h t w) = true ∧
      Credit p b (tested saved body inner (j+5)) view := by
  obtain ⟨t,_,result⟩ := countWithWrites source point who access types entry ready paid
  exact ⟨t,result⟩

#print axioms countWithWrites
#print axioms count
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
