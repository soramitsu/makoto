import OpenCoreCount
import OpenCoreCompatibility

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
namespace Long
open Example Example.CheckedMixed
set_option maxRecDepth 131072
set_option maxHeartbeats 130000000

def copy (n : Nat) : Schema.Stmt :=
  ⟨.Assign ⟨3,[]⟩ (.Copy 2),4+n,CheckedMixed.entry.span⟩

def widened (n : Nat) : Schema.Func :=
  let locals := CheckedMixed.entry.locals.modify 3 (fun d => {d with isMutable := true})
  let extra := (List.range n).map copy
  let tail : Schema.Stmt := ⟨.Return none,4+n,CheckedMixed.entry.span⟩
  {CheckedMixed.entry with locals,body := some (statements.dropLast ++ extra ++ [tail])}

def program (n : Nat) : Schema.Program :=
  {prog with fns := prog.fns.set 7 (widened n)}

/- The transformed Core is a new semantic test. It has no claimed
release identity. We must re-generate its entire ordered goal list. -/
theorem number : ((widened 40).body.getD []).length = 45 := by core_refl

theorem exhausted : General.regenerate (program 40) (General.ranks (program 40) 32) 32 = none :=
  by core_refl

theorem recovered : General.regenerate (program 40) (General.ranks (program 40) 64) 64 =
    some observed.goals := by core_refl

theorem valid : Valid observed.goals := by
  obtain ⟨_,_,_,gs,_,_,_,_,_,_,generated,_,_,_,_,_,_,_,proof⟩ := Count.application.1
  have eq : some observed.goals = some gs := Count.regenerate.symm.trans generated
  cases Option.some.inj eq
  exact proof

theorem verified : OpenCore.Verified (program 40) := fromGoals recovered valid

theorem noOldTable : Structured.regenerate (program 40) = none := by
  rw [← General.sameGoals]
  exact exhausted

#print axioms number
#print axioms exhausted
#print axioms recovered
#print axioms valid
#print axioms verified
#print axioms noOldTable
end Long
end Makoto.S1.CoreVC.Native.OpenCore
