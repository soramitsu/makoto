import HostTaskGate

/-! Both tasks use the same program decoded from the release. They
    may use different control budgets, console inputs and worlds. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Gate
open Schema Raw.Full HostLive GateRaw
open Machine.VC.Depth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f h : Func} {obs : Obs} {draw main : Control}
  {i depth : Nat} {store : Store} {bs : List UInt8}

variable [Goal.Meaning] [DecidableEq (Pair.Payload obs)]

theorem scheduled (ok : Bundle.Checked p f h draw main) (extra : Bundle.Depth.checks p = true)
    (a b : Limits) (pos : 0 < a.budget.depth) (pos' : 0 < b.budget.depth) :
    Correct p (Pair.driver (job a 6) (job b 5) obs)
      (Pair.invariant (accepts obs a 6) (accepts obs b 5) obs) 0 .fork :=
  Pair.sound
    (extend (depth := 3) extra ok.mainFn ok.startMain ok.mainFrame rfl (by decide) pos (parent ok))
    (extend (depth := 2) extra ok.drawFn ok.startDraw ok.drawFrame rfl (by decide) pos' (worker ok))

theorem fromBytes (verified : Bundle.Depth.verify bs = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      (∀ next, Package.AllGoals p next ∧ Package.Correct p next) ∧
      ∀ a b : Limits, 0 < a.budget.depth → 0 < b.budget.depth →
      Correct p (Pair.driver (job a 6) (job b 5) obs)
        (Pair.invariant (accepts obs a 6) (accepts obs b 5) obs) 0 .fork := by
  obtain ⟨p,_,_,_,_,unique,ok,package⟩ := Bundle.Depth.sound verified
  have extra : Bundle.Depth.checks p = true := by
    cases read : Release.decode bs with
    | none => simp [Bundle.Depth.verify,read] at verified
    | some q =>
      have dec : Raw.decodeAll bs = some q := by
        simpa only [Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
      have eq := (unique q).mp (Raw.represents dec)
      subst q
      simp only [Bundle.Depth.verify,read,Option.any_some,Bool.and_eq_true] at verified
      exact verified.2
  exact ⟨p,unique,package,scheduled ok extra⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Scheduled.Gate
