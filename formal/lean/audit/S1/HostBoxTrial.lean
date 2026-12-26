import HostBoxEntry

/-! Executable stream for the compiler fixture. Each time observation
    returns a prescribed signed value. Complete the table with the
    constructive witnesses from Host.permitted for other operations. -/
namespace Makoto.S1.HostBox.Trial
open HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def response (obs : Obs) (z : Int) (valid : Ty.i64.Fits z)
    (c : Host.Call Inputs) (s : Host.State) : {r : Host.Reply // Host.Admitted obs c s r} :=
  if clock : c.op = .unixSeconds then
    ⟨⟨z,[]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,clock,Host.shape,Host.endpoints,Host.success,
        Host.Inside,Host.deterministic,valid]⟩
  else if wipe : (Host.shape c.op).window = .wipe then
    ⟨⟨0,List.replicate s.buf.length 0⟩,by
      have eq : c.op = .wipe := by
        cases h : c.op <;> simp_all [Host.shape]
      simp [Host.Admitted,Host.rangeOK,Host.bounds,eq,Host.shape,Host.endpoints,Host.success,
        Host.Inside,Host.deterministic]
      decide⟩
  else
    let w := Host.bounds c s
    ⟨⟨-1,List.replicate (w.2-w.1).toNat 0⟩,by
      refine ⟨⟨show Ty.i64.Fits (-1) by decide,
        .inl (show -4095 ≤ (-1 : Int) ∧ (-1 : Int) ≤ -1 by decide)⟩,?_,?_,?_⟩
      · change if Host.Inside w s.buf.length then _ else _
        split
        · rename_i guard
          simp only [List.length_replicate]
          exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr guard.2.1)
        · exact show (-1 : Int) < 0 by decide
      · intro _ h
        contradiction
      · exact fun h => False.elim (wipe h)⟩

def tape (obs : Obs) (z : Int) (valid : Ty.i64.Fits z) : Machine.Tape obs
  | 0,a => response obs z valid a.call a.initial
  | 1,a => response obs 17 (by decide) a.call a.initial
  | _,a => response obs 33 (by decide) a.call a.initial

theorem first (obs : Obs) (z : Int) (valid : Ty.i64.Fits z) (a : HostLive.Site)
    (clock : a.call.op = .unixSeconds) : ((tape obs z valid) 0 a).val.status = z := by
  simp [tape,response,clock]

/-- The shared argument is excluded from the ownership count but the
    new name must still exceed its identity. -/
theorem borrowed (obs : Obs) (rs : Machine.Tape obs) (w : Effects.World) :
    let m : Raw.Full.Calls.State :=
      ⟨⟨0,{locals := [Raw.Full.boxed 40 Raw.Full.unit]},[0],[],none⟩,Raw.Full.Calls.noInput,[],0⟩
    Raw.Full.Calls.engine.books m = [] ∧ (initial ⟨m,w,rs⟩ 0 1).stock = [41] := by
  dsimp only
  constructor <;> cbv

#print axioms borrowed
#print axioms first
end Makoto.S1.HostBox.Trial
