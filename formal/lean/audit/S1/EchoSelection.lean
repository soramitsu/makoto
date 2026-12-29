import EchoPair
import EchoPortAssertions
import EchoFrameChecked

/-! One call-closed selection. Check slot assignments separately from
    semantic validity, then invoke the subset theorem on the same bytes. -/
namespace Makoto.S1.Raw.Full.Goal.EchoSelection
open Schema EchoRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def slots : List Nat := [6,11,12,17,19,20]

def supports (p : Program) (g : Obligation) : Bool :=
  EchoPair.accepts g || EchoPortLiteral.admitted p g ||
    (EchoModel.check p && decide (row g ∈ Shift.allRows ∨ row g ∈ Frame.allRows))

theorem sound {p : Program} [m : Meaning] (eqs : Follows p m) {g : Obligation}
    (ok : supports p g = true) : g.Valid p := by
  simp only [supports,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (pair | port) | ⟨model,mem⟩
  · exact EchoPair.valid pair
  · exact EchoPortLiteral.sound eqs port
  simp only [EchoModel.check,Bool.and_eq_true] at model
  obtain ⟨⟨_,dec⟩,port⟩ := model
  have exactModel : EchoModel.Exact m := fun xs h =>
    ⟨EchoDecimal.value eqs dec xs h,EchoPort.truth eqs dec port xs h⟩
  rcases mem with shift | frame
  · exact EchoRows.valid (Shift.complete _ shift) exactModel
  · exact EchoRows.valid (Frame.complete _ frame) exactModel

def twoShifts (p : Program) : Bool :=
  p.fns[12]?.any fun f => (goals p f).any fun gs =>
    decide (gs.map (·.claim) = EchoPair.candidates.map Prod.snd) && gs.all EchoPair.accepts

def check (p : Program) : Bool :=
  selected Shift.allRows p 6 && selected Frame.allRows p 20 &&
    EchoPortLiteral.check p && twoShifts p && Subset.passes p slots (supports p)

def verify (bs : List UInt8) := (Subset.readCore bs).any check

theorem certified {bs : List UInt8} (ok : verify bs = true) : Subset.Certified bs slots := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  apply Subset.certified (test := supports) (fun _ _ eqs _ => sound eqs)
  exact (Option.any_eq_true ..).mpr ⟨p,read,(Bool.and_eq_true_iff.mp pass).2⟩

#print axioms sound
#print axioms certified
end Makoto.S1.Raw.Full.Goal.EchoSelection
