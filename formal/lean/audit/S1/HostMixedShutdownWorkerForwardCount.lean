import HostMixedShutdownWorkerForwardGuard

/-! The count is bounded by the actual receive window. Prove the
    two casts and extent update against the worker's declared slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


open EchoReceive (put putOther putAt)

def extentTypes (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g => EchoReceive.localType g 14 (.Int .Usize) &&
    EchoReceive.localType g 15 (.Int .Usize)

def count (w : Start) (x : Int) := (reply w x).status.toNat
def amount (w : Start) (x y : Int) := put (flag w x y) 14 (number (count w x) .Usize)
def sum (w : Start) (x y : Int) := put (amount w x y) 15 (number (0 + count w x : Nat) .Usize)
def filled (w : Start) (x y : Int) := put (sum w x y) 5 (number (0 + count w x : Nat) .Usize)
def got (w : Start) (x y : Int) := put (filled w x y) 16 (number (count w x) .U64)

structure Counted (p : Schema.Program) (g : Func) (w : Start) (x y : Int) : Prop where
  cast : Machine.perform p (middle w x (flag w x y)) (.Let 14 (.Cast (.Copy 12) .Usize false)) =
    .ok {data := middle w x (amount w x y)}
  add : Machine.perform p (middle w x (amount w x y)) (.Let 15 EchoReceive.total) =
    .ok {data := middle w x (sum w x y)}
  assign : Machine.perform p (middle w x (sum w x y)) (.Assign ⟨5,[]⟩ (.Copy 15)) =
    .ok {data := middle w x (filled w x y)}
  last : Machine.perform p (middle w x (filled w x y)) (.Let 16 (.Cast (.Copy 12) .U64 false)) =
    .ok {data := middle w x (got w x y)}
  typedAmount : typed p g (amount w x y) = true
  typedSum : typed p g (sum w x y) = true
  typedFill : typed p g (filled w x y) = true
  typedGot : typed p g (got w x y) = true
  clear : EchoFrameCall.Clear (got w x y)

theorem Layout.counted (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (eff : Passing p g sp w x y) (tested : extentTypes p = true)
    (yes : 0 < (reply w x).status) : Counted p g w x y := by
  obtain ⟨_,_,seen⟩ := EchoReceive.receive h.who h.ready w.data.host.world w.data.host.tape
  have hi : (reply w x).status ≤ 4096 - (0 : Nat) := seen.status.2
  have bounds : 0 < (reply w x).status ∧ (reply w x).status ≤ 4096 := by omega
  have within : 0 + count w x ≤ 4096 := by unfold count;omega
  have first : EchoReceive.Free (amount w x y) := eff.free.put 14 (EchoReceive.numberFree ..)
  have next : EchoReceive.Free (sum w x y) := first.put 15 (EchoReceive.numberFree ..)
  have last : EchoReceive.Free (filled w x y) := next.put 5 (EchoReceive.numberFree ..)
  have original : (amount w x y).locals[5]? = some (number 0 .Usize) :=
    (putOther (by decide : 14 ≠ 5)).trans eff.used
  have copy14 : (amount w x y).locals[14]? = some (number (count w x) .Usize) :=
    putAt eff.free (by decide) _
  have copy15 : (sum w x y).locals[15]? = some (number (0 + count w x : Nat) .Usize) :=
    putAt first (by decide) _
  have status : (filled w x y).locals[12]? = some (number (reply w x).status .I64) := by
    unfold filled sum amount
    rw [putOther (by decide : 5 ≠ 12),putOther (by decide : 15 ≠ 12),putOther (by decide : 14 ≠ 12)]
    exact eff.original
  have decl := h.point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨_,usedAt⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := decl
  simp only [extentTypes,h.point.receive.worker,Option.any_some,Bool.and_eq_true] at tested
  have a : typed p g (amount w x y) = true := localWrite eff.typedFlag tested.1
    (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  have d : typed p g (sum w x y) = true := localWrite a tested.2
    (Static.hasFits (by rfl) (.number (EchoReceive.extent within)))
  have e : typed p g (filled w x y) = true := localWrite d usedAt
    (Static.hasFits (by rfl) (.number (EchoReceive.extent within)))
  have final : typed p g (got w x y) = true := localWrite e point.got
    (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))
  refine ⟨EchoReceive.ordinary h.who rfl
      (EchoReceive.cast g eff.free eff.original bounds (by decide : 14 ≤ 16) (.inl rfl)),
    EchoReceive.ordinary h.who rfl (EchoReceive.add g first original copy14 within),
    EchoReceive.assignment h.who next copy15,
    EchoReceive.ordinary h.who rfl
      (EchoReceive.cast g last status bounds (by decide : 16 ≤ 16) (.inr rfl)),
    a,d,e,final,last.put 16 (EchoReceive.numberFree ..),?_⟩
  simp only [typed,Bool.and_eq_true,beq_iff_eq] at final
  rw [final.1,h.point.width]
  decide

#print axioms Layout.counted
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
