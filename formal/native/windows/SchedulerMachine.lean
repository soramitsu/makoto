/- Execute the /2 mk_rt_yield function under the Windows scheduler's
   semaphore contract. scheduler_machine.py checks the whole COFF section,
   its relocations and the identity of the shared workers variable. -/
import Raw
import Scheduler

namespace Windows.SchedulerMachine
open Scheduler

-- Packed little-endian code before relocation.
def codeSection : Bool → Nat × Nat
  | false => (84, 0xe800000001b9c328c483480575c0850000000015ffffffffffba0f74c98548000000000d8b480000000015ffc9312874c0850000000015ffc0314500000001ba1274c98548000000000d8b4828ec8348)
  | true => (104, 0xd42000209400000052800020d65f03c0a8c14ffe35000060d63f0100f94001081280000190000008b40000c0f9402660d63f0100f94001082a1f03e090000008340001c0d63f0100f9400108aa1f03e25280002190000008b40000e0f940266090000253a9bf4ffe)

private def base := 0x140001000
private def globals := base + 0x2000
private def workers := globals + 72
private def release := base + 0x3000
private def sleep := release + 8
private def wait := release + 16
private def abort := release + 24
private def caller := release + 32

-- One layout. On ARM64 each ADRP targets globals. Both workers loads
-- already encode the +72 offset in _MergedGlobals. Relocate the three
-- IAT loads (scaled by eight) and the direct BL to exit.
private def fixes (arm : Bool) : Nat :=
  let atByte := fun pos value : Nat => value <<< (8 * pos)
  if arm then
    let page := fun pos => atByte pos 0x40000000
    -- The first ADRP's COFF addend (72 encoded in immhi:immlo)
    -- resolves to the same page as the beginning of _MergedGlobals.
    atByte 4 (0x40000000 - 0x240) + page 16 + page 40 + page 64 +
      atByte 28 (64 <<< 10) + atByte 48 (65 <<< 10) + atByte 72 (66 <<< 10) +
      atByte 96 ((abort - (base + 96)) / 4)
  else
    let rel := fun pos addr => atByte pos (addr - (base + pos + 4))
    rel 7 workers + rel 26 (globals + 512) + rel 38 (globals + 520) +
      rel 45 workers + rel 61 (globals + 528) + rel 80 abort

-- A stable semaphore handle, or NULL when the pool is disabled.
private def semaphore := Val.num 0x114
private def image (arm enabled : Bool) : Image :=
  let (size, body) := codeSection arm
  ⟨arm, base, base, fetch arm base size (body + fixes arm), [],
    [(workers, if enabled then semaphore else .num 0),
     (globals+512, .image release), (globals+520, .image sleep),
     (globals+528, .image wait)], {}⟩

private def entry (p : Image) : State :=
  let s := initial p
  if p.arm then {s with regs := setReg (setReg s.regs 30 (.image caller)) 19 (.num 123)}
  else {s with regs := setReg s.regs 4 (.stack 4040), stack := s.stack.put 4040 8 (.image caller)}

inductive Call where
  | give (ok : Bool) | pause | take (ok : Bool) | returned | exitOne
  deriving DecidableEq, Repr

-- Drop volatile registers and shadow space. The ARM64 code keeps the
-- globals page in the ABI-preserved X19 across both of the first calls.
private def resume (p : Image) (s : State) (sp : Nat) (result : Val) : Option State := do
  let ret ← if p.arm then some (getReg s.regs 30) else load p s (.stack sp) 8
  let top := if p.arm then sp else sp + 8
  let stack := if p.arm then s.stack else s.stack.clear sp (sp+40)
  let kept := if p.arm then setReg 0 19 (getReg s.regs 19) else 0
  let regs := setReg (setReg kept p.sp (.stack top)) 0 result
  return {s with pc := ret, regs, stack}

-- ReleaseSemaphore is a BOOL, while waiting successfully returns DWORD
-- WAIT_OBJECT_0. Preserve the distinction even on the failure branches.
private def run (p : Image) (gave took : Bool) : Nat → State → Option (List Call)
  | 0, _ => none
  | n+1, s => do
    let .image pc := s.pc | none
    if pc < release then
      return ← run p gave took n (← execute p s (← p.code pc))
    let sp ← s.sp p
    if pc = caller then
      guard (sp = (if p.arm then 4096 else 4048))
      guard (!p.arm || getReg s.regs 19 == Val.num 123)
      return [.returned]
    guard (sp = (if p.arm then 4080 else 3992))
    let arg := fun a b => getReg s.regs (if p.arm then a else b)
    if pc = abort then
      guard ((arg 0 1).low 32 = .num 1)
      return [.exitOne]
    let (call, result) ← (do
      if pc = sleep then
        guard ((arg 0 1).low 32 = .num 0)
        return (Call.pause, Val.unknown)
      guard (arg 0 1 = semaphore)
      if pc = release then
        guard ((arg 1 2).low 32 = .num 1 ∧ arg 2 8 = .num 0)
        return (Call.give gave, if gave then .nonzero32 else .num 0)
      guard (pc = wait ∧ (arg 1 2).low 32 = .num 0xffffffff)
      return (Call.take took, if took then .num 0 else .nonzero32))
    return call :: (← run p gave took n (← resume p s sp result))

def observe (arm enabled gave took : Bool) : Option (List Call) :=
  let p := image arm enabled
  run p gave took 32 (entry p)

-- Bypass the COFF equality test to exercise the argument checks in the
-- executor itself. Change the release count from one to zero, then the
-- timeout from INFINITE to 0xfffffffe, independently on each target.
private def altered (arm : Bool) (offset mask : Nat) : Option (List Call) :=
  let (size, body) := codeSection arm
  let changed := body ^^^ (mask <<< (8 * offset))
  let p := { image arm true with code := fetch arm base size (changed + fixes arm) }
  run p true true 32 (entry p)

#guard (altered false 17 1).isNone
#guard (altered false 55 1).isNone
#guard (altered true 20 32).isNone
#guard (altered true 68 32).isNone

set_option maxHeartbeats 8000000
set_option maxRecDepth 90000

def expected (enabled gave took : Bool) : List Call :=
  if !enabled then [.pause, .returned]
  else if !gave then [.give false, .exitOne]
  else [.give true, .pause, .take took, if took then .returned else .exitOne]

theorem checked (arm enabled gave took : Bool) :
    observe arm enabled gave took = some (expected enabled gave took) := by
  cases arm <;> cases enabled <;> cases gave <;> cases took <;> decide +kernel

-- Only successful semaphore calls change the permit count. Sleep(0)
-- and a failed call are not semaphore transitions.
def actions : List Call → List Event
  | [] => []
  | .give true :: cs => .leave :: actions cs
  | .take true :: cs => .enter :: actions cs
  | _ :: cs => actions cs

-- A local projection with no intervening peer steps. If the wait fails,
-- exit(1) ends the trace while the task is outside the worker pool.
theorem permits (arm enabled gave took stopped : Bool) (n : Nat) (peers : List Task) :
    ∃ cs, observe arm enabled gave took = some cs ∧
      History ⟨.running, stopped⟩ peers n (actions cs)
        ⟨if enabled && gave && !took then .idle else .running, stopped⟩ peers
        (if enabled && gave && !took then n+1 else n) := by
  refine ⟨_, checked arm enabled gave took, ?_⟩
  cases enabled
  · exact .done
  cases gave
  · exact .done
  cases took
  · exact .own .leave .done
  · exact .own .leave (.own .enter .done)

private theorem appendHistory (before : History t ps n xs u qs m)
    (after : History u qs m ys v rs k) : History t ps n (xs ++ ys) v rs k := by
  induction before with
  | done => exact after
  | own step _ ih => exact .own step (ih after)
  | peer step _ ih => exact .peer step (ih after)

-- The waiting thread need not be the one to acquire the permit it gave
-- up. Insert an arbitrary legal interval (including a cancellation) with
-- a permit available when the wait succeeds.
theorem interleaved (arm : Bool)
    (middle : History ⟨.idle, c⟩ ps (n+1) events ⟨.idle, d⟩ qs (m+1)) :
    ∃ left right, observe arm true true true = some (left ++ right) ∧
      History ⟨.running, c⟩ ps n (actions left ++ events ++ actions right)
        ⟨.running, d⟩ qs m := by
  exact ⟨[.give true, .pause], [.take true, .returned], checked arm true true true,
    .own .leave (appendHistory middle (.own .enter .done))⟩

end Windows.SchedulerMachine
