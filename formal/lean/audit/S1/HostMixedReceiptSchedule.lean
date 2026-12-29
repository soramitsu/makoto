import HostMixedReceiptOrder

/-! Guide direct replay with the lengths of the supplied
    weight vectors. Opposite rows stop propagation, while a difference
    cycle may stop a pending split. See native_proof/lower.rs and
    lower_prefix.rs. The hints are untrusted. Every proposed branch
    still has to pass the original checker in the given order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Order

open NativeProof EvidenceReplay

def signed (mark : (Nat → Int) × Bool) (i : Nat) : Int :=
  if mark.2 then mark.1 i else (if i = 0 then -1 else 0) - mark.1 i

def opposite (width : Nat) (marks : Prefix.Marks) : Bool :=
  match marks.reverse with
  | [] => false
  | last :: earlier => earlier.any fun prev =>
    signed last 0 + signed prev 0 < 0 &&
    (List.range width).all fun i => signed last (i+1) + signed prev (i+1) == 0

structure Arc where
  src : Nat
  dst : Nat
  cost : Int

def arc (width : Nat) (mark : (Nat → Int) × Bool) : Option Arc :=
  let nonzero := (List.range' 1 width).filterMap fun i =>
    let c := signed mark i
    if c = 0 then none else some (i,c)
  let k := signed mark 0
  match nonzero with
  | [(i,1)] => some ⟨i,0,k⟩
  | [(i,-1)] => some ⟨0,i,k⟩
  | [(i,1),(j,-1)] => some ⟨i,j,k⟩
  | [(i,-1),(j,1)] => some ⟨j,i,k⟩
  | _ => none

def tighten (prev : Array Int) (e : Arc) : Array Int :=
  let bound := prev[e.src]?.getD 0 + e.cost
  if bound < prev[e.dst]?.getD 0 then prev.setIfInBounds e.dst bound else prev

def cycle (edges : List Arc) : Nat → Array Int → Bool
  | 0, _ => true
  | n+1, ds =>
    let next := edges.foldl tighten ds
    if next == ds then false else cycle edges n next

def conflicts (width : Nat) (marks : Prefix.Marks) : Bool :=
  decide (marks.length ≥ 3) &&
    cycle (marks.filterMap (arc width)) (width+1) (Array.replicate (width+1) 0)

def hints (width : Nat) (ws : List EvidenceReplay.Weights) : Scheduler.Hints :=
  let sizes := (ws.map List.length).eraseDups
  let possible := fun (ms : Prefix.Marks) => sizes.contains ms.length
  ⟨fun m => possible m && opposite width m, fun _ m => possible m && conflicts width m, fun _ => false⟩

def direct (raw : Bytes) (g : Obligation) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .direct) &&
      (ranked g).any fun h =>
        let cert : Raw.Full.Goal.Cert.Certificate := {
          expected := c.toExpected, bytes := raw, kernelFuel := 300000,
          fuel := 16384, hints := hints (h.binders.length+1) c.weights }
        cert.covers Raw.Full.Goal.Cert.Steps.checker h

theorem certified [Meaning] {p : Schema.Program} {g : Obligation} {raw : Bytes}
    (yes : direct raw g = true) : g.Valid p := by
  simp only [direct,Option.any_eq_true,Bool.and_eq_true] at yes
  obtain ⟨_,_,_,_,made,ok⟩ := yes
  exact transferred made (Raw.Full.Goal.Cert.certified ok)

end Receipts.Order

#print axioms Receipts.Order.certified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
