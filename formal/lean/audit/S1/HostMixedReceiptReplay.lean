import HostMixedReceiptBounds

/-! The original weights must certify the reconstructed question. The
    existing direct and interval routes use the same audited checker. A
    projection choice and a scheduler budget can only cause rejection.
    A false verdict leaves the question open on this path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts
open NativeProof EvidenceReplay

/-- Shifted length variables have odd identifiers. Keep the earlier
    search budget for conclusions involving them. Searching more deeply
    pays off for the larger branch tables of scalar conclusions. -/
def searchFuel (g : Obligation) : Nat :=
  if g.binders.any (fun x => x.id % 2 == 1 && Intervals.mentions x.name g.claim)
  then 768 else 4096

def bounded : Raw.Full.Goal.Package.Replay Bytes where
  check raw g := (Raw.Full.Goal.Package.fromFile raw g).any fun (bounds,c) =>
    let c := {c with fuel := searchFuel g}
    if bounds then Raw.Full.Goal.Cert.Bounds.Product.covers Raw.Full.Goal.Cert.Steps.checker c g
    else c.covers Raw.Full.Goal.Cert.Steps.checker g
  sound := by
    intro _ p raw g pass
    cases hit : Raw.Full.Goal.Package.fromFile raw g with
    | none => simp [hit] at pass
    | some pair =>
      obtain ⟨b,c⟩ := pair
      let limited := {c with fuel := searchFuel g}
      cases b with
      | false =>
        exact Raw.Full.Goal.Cert.certified
          (by simpa [hit] using pass : limited.covers Raw.Full.Goal.Cert.Steps.checker g = true)
      | true =>
        exact Raw.Full.Goal.Cert.Bounds.Product.certified Raw.Full.Goal.Cert.Steps.checker
          (by simpa [hit] using pass :
            Raw.Full.Goal.Cert.Bounds.Product.covers Raw.Full.Goal.Cert.Steps.checker limited g = true)

def assess (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  let interval := (EvidenceRead.read raw).any fun e => decide (e.translation = .bounds)
  [true,false].any fun b => (Intervals.project interval b (dutyOf g)).any (bounded.check raw)

theorem assessed {raw : Bytes} {g : Ukehi.Claim} (yes : assess raw g = true) :
    ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  intro p m
  letI : Meaning := m
  unfold assess at yes
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp yes
  simp only [Option.any_eq_true] at hit
  obtain ⟨_,made,pass⟩ := hit
  exact asDuty.mp (Intervals.projected made (bounded.sound pass))

def answer (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) : Bool :=
  match rows[i]?, ls[i]? with
  | some raw, some (_,g) => assess raw g
  | _,_ => false

theorem answered {rows : List Bytes} {ls : List Ukehi.Line} {i : Nat}
    {raw : Bytes} {k : Ukehi.Label} {g : Ukehi.Claim}
    (rawAt : rows[i]? = some raw) (line : ls[i]? = some (k,g))
    (yes : answer rows ls i = true) :
    ∀ m : Meaning, ∀ p : Schema.Program, @Ukehi.Claim.valid m p g :=
  fun m p => assessed (raw := raw) (by simpa [answer,rawAt,line] using yes) p m

end Receipts

#print axioms Receipts.bounded
#print axioms Receipts.assessed
#print axioms Receipts.answered
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
