import CoreVCMixedCoverage
import CoreVCStructuredReceipt

/-! Main has its own obligations. The replay theorem for structured
entries gives a sufficient bound, which we eliminate for the full trace. -/
namespace Makoto.S1.CoreVC.Native.FullTrace
set_option autoImplicit false

theorem structured {p : Schema.Program} (good : Structured.Correct p) : Complete p := by
  obtain ⟨procs,_,i,f,raw,_,t,_,d,start,_,pos,_,code,ret,_,_,_,_,frame,stable,_⟩ := good
  have done := (stable 32 d (Nat.le_refl _) (Nat.le_refl _)).1
  obtain ⟨es,trace,valid⟩ := fromBlock (covered procs _ _) done
  exact ⟨procs,i,f,raw,t,es,start,pos,code,ret,frame,valid,
    fun u ys => ⟨fun h => unique h trace,fun ⟨e,q⟩ => e ▸ q ▸ trace⟩⟩

theorem whole {k : NativeProof.DirectAffineGoal.Kernel} {prelude : List UInt8}
    {pkg : Published.Package} (ok : Structured.Replay.check k prelude pkg = true) :
    (∃ p, Windows.CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p) ∧
    ∀ p, Windows.CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p →
      Structured.Complete p (Mixed.ranks p) ∧ Structured.Verified p ∧ Complete p := by
  obtain ⟨existsProg,checked⟩ := Structured.Replay.total ok
  refine ⟨existsProg,?_⟩
  intro p seen
  obtain ⟨all,verified⟩ := checked p seen
  exact ⟨all,verified,structured verified.1⟩

#print axioms structured
#print axioms whole
end Makoto.S1.CoreVC.Native.FullTrace
