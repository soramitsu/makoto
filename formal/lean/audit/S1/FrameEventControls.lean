import FrameEventHistory

/-! Interpreter controls with a result slot initialized before the
    loop, including the zero-iteration case. The helper receives a
    mutable flag, clears it and returns a Boolean along either a direct
    or a conditional path. -/

namespace NativeProof.Frames.Storage.Memory.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Trials

def signature : Sig := ⟨[(.mutable,.flag)],.flag⟩

def helper (branch answer : Bool) : TypedFn :=
  ⟨[.flag],signature,[.assign ⟨0,none⟩ (.bool false),
    if branch then .branch (.bool answer) [.ret (.bool true)] [.ret (.bool false)]
      else .ret (.bool answer)]⟩

def root : TypedFn :=
  ⟨[.flag,.flag,.flag],signature,[.letv 2 (.use (.bool false)),
    .loop [] (.copy 0) [.call 1 5 [.mutable 0],.assign ⟨2,none⟩ (.copy 1)],
    .ret (.copy 2)]⟩

def program (branch answer : Bool) : Program
  | 5 => some (helper branch answer)
  | 6 => some root
  | _ => none

def passes (branch on : Bool) := if on then (if branch then 16 else 15) else 6

def ticks (branch on : Bool) := if on then (if branch then 10 else 9) else 4

def finals : Locals := #[.live ⟨.val,.flag false⟩]

theorem report (branch answer on : Bool) :
    run (program branch answer) (passes branch on) (start root [.flag on]) =
      some (.returned (ticks branch on) (.flag (on && answer)) finals) := by
  cases branch <;> cases answer <;> cases on <;> rfl'

theorem path (branch answer on : Bool) (h : Heap) :
    ∃ h' s, Path evaluate (program branch answer) (passes branch on)
        (initial h root [.flag on]) ⟨h',.returned (ticks branch on) (.flag (on && answer)) s⟩ ∧
      cells h' s = finals := by
  apply returns.mp
  rw [entry]
  exact report branch answer on

def rows : List (List Nat) :=
  [false,true].flatMap fun branch =>
    [false,true].flatMap fun answer =>
      [false,true].map fun on =>
        let out := run (program branch answer) (passes branch on) (start root [.flag on])
        match out with
        | some (.returned cost (.flag result) s) =>
          match s[0]?.bind Cell.value with
          | some (.flag saved) =>
            [branch.toNat,answer.toNat,on.toNat,cost,result.toNat,s.size,saved.toNat]
          | _ => []
        | _ => []

theorem count : rows.length = 8 := by decide

run_cmd do
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``path
  checkNativeProofAxioms ``count

end Trials

end NativeProof.Frames.Storage.Memory.Events
