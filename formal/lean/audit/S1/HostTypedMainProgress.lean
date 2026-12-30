import HostTypedMainCheck

/-! Compare arbitrary live prefixes against a known endpoint. When
    the endpoint is a return, account for the closing effect too. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}

variable {b : Raw.Budget} {o : HostBox.Oracle} {n k : Nat}
    {q z y : Raw.Config Raw.Window} {s u t : HostBox.Memory obs}
    {out : Dispatch.Rules.AnswerOf obs}

theorem liveOrder
    (first : Live Raw.machine (HostReserve.engine obs o) p f b k q s z u)
    (second : Live Raw.machine (HostReserve.engine obs o) p f b n q s y t) :
    (k < n ∧ ∃ d, Go Raw.machine (HostReserve.engine obs o) p f b z u d) ∨
    (k = n ∧ z = y ∧ u = t) ∨
    (n < k ∧ ∃ d, Go Raw.machine (HostReserve.engine obs o) p f b y t d) := by
  induction first generalizing n with
  | here =>
    cases second with
    | here => exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    | more go _ => exact .inl ⟨Nat.succ_pos _,_,go⟩
  | more go _ ih =>
    cases second with
    | here => exact .inr (.inr ⟨Nat.succ_pos _,_,go⟩)
    | more step later =>
      have same := step.1
      rw [go.1] at same
      cases same
      rcases ih later with ⟨lt,move⟩|⟨eq,rest⟩|⟨lt,move⟩
      · exact .inl ⟨Nat.succ_lt_succ lt,move⟩
      · exact .inr (.inl ⟨congrArg Nat.succ eq,rest⟩)
      · exact .inr (.inr ⟨Nat.succ_lt_succ lt,move⟩)

def Advances (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : HostBox.Oracle)
    (c : Raw.Config Raw.Window) (m : HostBox.Memory obs) : Prop :=
  let eng := HostReserve.engine obs o
  (∃ d, Go Raw.machine eng p f b c m d) ∨
  ∃ d v, effectAt Raw.machine eng p f m c.live.stack = .ok d ∧ eng.shape p f d.data = true ∧
    (Raw.step Raw.machine p b d.advice c).status = .returned ∧
    d.result = some v ∧ eng.finish p f d.data v = true

theorem returnedAdvances
    (ok : drive Raw.machine (HostReserve.engine obs o) p f b n q s = .success out)
    (path : Live Raw.machine (HostReserve.engine obs o) p f b k q s z u) :
    k < n ∧ Advances p f b o z u := by
  induction path generalizing n out with
  | here =>
    cases n with
    | zero => contradiction
    | succ n =>
      refine ⟨Nat.succ_pos _,?_⟩
      rw [drive] at ok
      dsimp only at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i d effect
      split at ok <;> try contradiction
      rename_i shape
      split at ok <;> try contradiction
      · rename_i status result
        exact .inl ⟨d,effect,shape,status,result⟩
      · rename_i v status result
        split at ok <;> try contradiction
        exact .inr ⟨d,v,effect,shape,status,result,by assumption⟩
  | @more k c _ _ _ d go _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [drive,unspent (.inl go.2.2.1),Bool.false_eq_true,if_false,
        go.1,go.2.1,if_true,go.2.2.1,go.2.2.2] at ok
      cases rest : drive Raw.machine (HostReserve.engine obs o) p f b n
          (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success last =>
        have next := ih rest
        exact ⟨Nat.succ_lt_succ next.1,next.2⟩

#print axioms liveOrder
#print axioms returnedAdvances
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
