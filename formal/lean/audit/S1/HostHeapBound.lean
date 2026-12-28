import HostHeapStock

/-! Increasing interpreter fuel and appending enough unused names
    leaves the result unchanged unless the shorter execution ran
    out of fuel. The control potential rules out this last case. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n m : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : HostBox.Memory obs} {o : Oracle} {extra : List Nat}

def enlarge (extra : List Nat) : Run C obs → Run C obs
  | .rejected why site ticks => .rejected why site ticks
  | .success out => .success {out with
      memory := grow out.memory extra
      history := out.history.map (fun z => grow z extra)}

theorem before (r : Run C obs) (d : HostBox.Change obs) :
    enlarge extra (r.before d) =
      (enlarge extra r).before {d with data := grow d.data extra} := by
  cases r <;> rfl

theorem compare (enough : n ≤ s.stock.length) (more : n ≤ m) :
    drive cur (HostReserve.engine obs o) p f b m c (grow s extra) =
      enlarge extra (drive cur (HostReserve.engine obs o) p f b n c s) ∨
    (n ≤ Raw.rank b c ∧ ∃ site ticks,
      drive cur (HostReserve.engine obs o) p f b n c s = .rejected .limit site ticks) := by
  induction n generalizing m s c with
  | zero => exact .inr ⟨Nat.zero_le _,_,_,rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [drive]
      cases spent cur b c <;> simp only [ite_true,Bool.false_eq_true,ite_false]
      case true => exact .inl rfl
      rw [effectMore (show 0 < s.stock.length by omega)]
      cases call : effectAt cur (HostReserve.engine obs o) p f s c.live.stack with
      | error => exact .inl rfl
      | ok d =>
        have typed : (HostReserve.engine obs o).shape p f (grow d.data extra) =
            (HostReserve.engine obs o).shape p f d.data := rfl
        have finish (v : Raw.Full.Value) : (HostReserve.engine obs o).finish p f (grow d.data extra) v =
            (HostReserve.engine obs o).finish p f d.data v := rfl
        simp only [extend,typed]
        cases shape : (HostReserve.engine obs o).shape p f d.data <;>
          simp only [ite_true,Bool.false_eq_true,ite_false]
        case false => exact .inl rfl
        cases status : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
          try exact .inl rfl
        · have go : Go cur (HostReserve.engine obs o) p f b c s d := ⟨call,shape,status,ret⟩
          have cost := HostReserve.budget (Live.more go (.here _ _))
          have rank := Raw.decreases cur p b d.advice c (by rw [status]; rfl)
          rcases ih (m := m) (s := d.data) (c := (Raw.step cur p b d.advice c).state)
              (by omega) (by omega) with same | ⟨bound,site,ticks,cut⟩
          · left
            rw [before,same,ret]
          · right
            rw [cut]
            exact ⟨by omega,site,ticks,rfl⟩
        · left
          simp only [finish]
          split <;> rfl

#print axioms compare
end Makoto.S1.HostReserve.VC.Bound
