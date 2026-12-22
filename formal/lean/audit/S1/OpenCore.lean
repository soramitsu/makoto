import OpenCoreInverse
import OpenCoreLong
import OpenCoreNegative

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/-- Acceptance implies S1 correctness on the decoded Core. In addition
to the nonvacuous entry and procedure claims in Verified, the translated
runs are exactly the machine observations. On returns they agree with
the original big-step rules, for any work item and initial frame. -/
theorem sound {m : Mode} {k : Model} {prelude : List UInt8} {pkg : Published.Package}
    (ok : check m k prelude pkg = true) :
    (∃ p, Decoded pkg p) ∧ ∀ p, Decoded pkg p →
      Ledger m k prelude pkg p ∧ Verified p ∧
      (∀ xs, Makoto.S1.Correct (translate p xs) ↔
        ∀ i c, Begins p i xs c → Direct p i xs c) ∧
      (∀ xs i c d x, (∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c d x g)
        ↔ Observed p i c d x) ∧
      (∀ i xs w u v,
        (∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) (Machine.start w []) ⟨[],u⟩ (.ret v) g)
          ↔ (∃ es, FullTrace.Eval p w u es) ∧ v = result p i ⟨[],u⟩) := by
  obtain ⟨seen,all⟩ := bytes ok
  exact ⟨seen,fun p read => ⟨(all p read).1,(all p read).2,direct_iff p,observe p,returns_iff p⟩⟩

theorem applied :
    let p := Example.CheckedMixed.prog
    Verified p ∧ (∀ x : Int, 0 ≤ x ∧ x ≤ 255 →
      ∃ u, Calls.Answer Example.CheckedMixed.count Example.CheckedMixed.decl [x] u x ∧
        Returns p 5 [x] (start Example.CheckedMixed.count Example.CheckedMixed.decl.stmts [x])
          u (some x)) ∧
    ∃ u, Returns p 7 [] (start Example.CheckedMixed.entry Example.CheckedMixed.statements.dropLast []) u none ∧
      [u 0,u 1,u 2,u 3] = [some 9,some 9,some 255,some 255] :=
  ⟨Count.application.2,Count.everyByte,Count.entryResult⟩

#print axioms sound
#print axioms applied
end Makoto.S1.CoreVC.Native.OpenCore
