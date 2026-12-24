import OpenCoreCount

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
namespace Negative
open Example Example.CheckedMixed
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

/- The first statement is a real supported assertion of 0 = 1.
The endpoint of the one-edge prefix is a failing check. The rejection
theorem quantifies over all three modes and all possible evidence. -/
def falseSpec : Schema.Spec :=
  let s := CheckedMixed.entry.span
  ⟨.Binary .Eq ⟨.Int "0",.MathInt,s⟩ ⟨.Int "1",.MathInt,s⟩,.Bool,s⟩

def assertion : Schema.Stmt := ⟨.Ghost (.Assert falseSpec .Auto),0,CheckedMixed.entry.span⟩
def ret : Schema.Stmt := ⟨.Return none,1,CheckedMixed.entry.span⟩
def bad : Schema.Func := {CheckedMixed.entry with body := some [assertion,ret]}
def program := {prog with fns := prog.fns.set 7 bad}
def source := OpenCore.start bad [assertion] []
def endpoint : Config :=
  ⟨[.instr bad (.basic (.inl (.check (.bin .eq (.lit 0) (.lit 1))))),.block bad []],initial []⟩

theorem pre : Begins program 7 [] source := by
  have e : program.entry = some 7 := CheckedMixed.start
  have read : program.fns[7]? = some bad := by core_refl
  have body : bad.body = some [assertion,ret] := rfl
  exact .main rfl e read body ⟨ret,rfl,rfl⟩

theorem path : Prefix program source 1 endpoint :=
  .snoc .nil (show step program source = some (.silent,endpoint) by core_refl)

theorem dead : step program endpoint = none := by core_refl

theorem generated : (General.regenerate program (General.ranks program 64) 64).map List.length =
    some 9 := by core_refl

theorem fault : ∃ g, Makoto.S1.Run (translate program []) (execute program 7 []) source
    endpoint (.fault failure) g :=
  (observe ..).mpr ⟨⟨1,path⟩,rfl,dead,rfl⟩

theorem incorrect : ¬ Makoto.S1.Correct (translate program []) := stuck pre path rfl dead

theorem invalid {n : Nat} {r : Calls.Rank} {gs : List Goal}
    (ok : General.regenerate program r n = some gs) : ¬ Valid gs :=
  fun valid => incorrect ((fromGoals ok valid).correct [])

theorem rejected (m : Mode) (k : Model) (prelude : List UInt8) (pkg : Published.Package)
    (read : Decoded pkg program) : check m k prelude pkg ≠ true :=
  cannotStick read pre path rfl dead

#print axioms pre
#print axioms path
#print axioms dead
#print axioms generated
#print axioms fault
#print axioms incorrect
#print axioms invalid
#print axioms rejected
end Negative
end Makoto.S1.CoreVC.Native.OpenCore
