import TopWrappers

/-! Nonvacuity checks and path theorems on the freshly extracted program. -/
namespace NiuePay.TopControl
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem correspondence {α : Type} (ext : Handler α) (depth : Nat)
    (proc : Proc) (args : List Nat) (w : World α)
    (ok : Covered (run (checked sail) ext depth proc args w)) :
    run generated ext depth proc args w = run sail ext depth proc args w :=
  agree same ext depth proc args w ok

theorem dispatch_correspondence {α β : Type}
    (decode : Decode β) (deq : ∀ isa word see, decode true isa word see = decode false isa word see)
    (body : Resume α β) (other : Handler α) (depth : Nat) (proc : Proc)
    (args : List Nat) (w : World α)
    (ok : Covered (run (checked sail) (link decode body other false) depth proc args w)) :
    run generated (link decode body other true) depth proc args w =
    run sail (link decode body other false) depth proc args w :=
  linked_agree same decode deq body other depth proc args w ok

theorem default_a64 {α : Type} (w : World α) (ext : Handler α) (depth : Nat) :
    run sail ext (depth+1) .condition [0] w = .ok w 14 0 ∧
    run generated ext (depth+1) .condition [0] w = .ok w 14 0 := ⟨rfl,rfl⟩

/-- Nonhalted A64 enters the external decoder at the post-Halted PC, passing
the incoming word. The result is open, including arbitrary state changes,
throws and termination. -/
def asUnit {α : Type} : Outcome α → Outcome α
  | .ok w _ _ => .ok w 0 0
  | .thrown w e => .thrown w e
  | .outside why => .outside why
  | .stop w => .stop w

theorem enter_a64 {α : Type} (ext : Handler α) (w u : World α) (word pad fuel : Nat)
    (h : ext "Halted" [] w = .ok u 0 pad) :
    run generated ext (fuel+2) .attempt [0,word] w =
      asUnit (ext "__DecodeA64" [u.reg .pc,word] u) := by
  simp only [run, generated, n194, n193, n192, n191, n190, n189, n188,
    n204, n203, n202, n201, n200, n199, n198, n197, n196, n195,
    eval, val, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, if_true, Nat.one_ne_zero, if_false, h]
  cases ext "__DecodeA64" [u.reg .pc,word] u <;> rfl

namespace Paths

abbrev Event := String × List Nat
abbrev Attempt := Int × Nat × Nat × Nat × Nat
structure History where
  calls : List Event := []
  attempts : List Attempt := []

inductive Mode
  | normal | branch (target : Nat) | retry (newSEE : Int) | repeatSEE (newSEE : Int)
  | serror (payload : Nat) | other (payload : Nat) | pending | thumb | arm

def start (pc : Nat) (a32 : Bool := false) : World History :=
  { reg := fun r => match r with
      | .pc => pc
      | .branch => 9
      | .nrw | .thumb => a32.toNat
      | _ => 0
    see := 7
    aux := {} }

def script (mode : Mode) (word : Nat) : Handler History := fun sym args w =>
  let v := {w with aux.calls := (sym,args)::w.aux.calls}
  match sym with
  | "TakePendingInterrupts" =>
    match mode with
    | .serror p => .thrown v ⟨4,p⟩
    | .other p => .thrown v ⟨5,p⟩
    | _ => .ok v 0 0
  | "UsingAArch32" => .ok v (v.reg .nrw) 0
  | "ThisInstrAddr" => .ok v (v.reg .pc) 0
  | "CreateAccDescIFetch" => .ok v 73 0
  | "AArch64_MemSingle_read" | "AArch32_MemSingle_read" => .ok v word 0
  | "__DecodeA64" =>
    let a := (v.see,v.reg .enc,v.reg .opcode,v.reg .cond,v.reg .branch)
    let d := {v with aux.attempts := a :: v.aux.attempts}
    match mode with
    | .branch target => .ok ((d.write .pc target).write .taken 1) 0 0
    | .retry next =>
      if v.aux.attempts.isEmpty then .thrown {d with see := next} ⟨0,0⟩ else .ok d 0 0
    | .repeatSEE next => .thrown {d with see := next} ⟨0,0⟩
    | .pending => .thrown d ⟨4,1⟩
    | _ => .ok d 0 0
  | "AArch64_UndefinedFault" => .thrown v ⟨3,0⟩
  | _ => .ok v 0 0

inductive Observation
  | done (pc : Nat) (see : Int) (calls : List Event) (attempts : List Attempt)
  | escaped (fault : Fault) (calls : List Event)
  | outside (why : Boundary)
  | stopped

def observe : Outcome History → Observation
  | .ok w _ _ => .done (w.reg .pc) w.see w.aux.calls.reverse w.aux.attempts.reverse
  | .thrown w e => .escaped e w.aux.calls.reverse
  | .outside why => .outside why
  | .stop _ => .stopped

def interrupt : List Event :=
  [("Halted",[]), ("TakePendingInterrupts",[0,1,1,1,1,1,1])]

def fetch64 (pc : Nat) : List Event := interrupt ++ [
  ("CheckResetCatch",[]), ("EDSCR_read",[]), ("EDSCR_write",[2^25]), ("ThisInstrAddr",[64]),
  ("CreateAccDescIFetch",[]), ("SetBTypeCompatible",[0]), ("CheckSoftwareStep",[]),
  ("AArch64_CheckPCAlignment",[]), ("AArch64_MemSingle_read",[pc,4,73,1]),
  ("AArch64_CheckIllegalState",[]), ("PMUEvent",[27]), ("SPEPreExecution",[])]

def attempt (pc word : Nat) : List Event := [("Halted",[]), ("__DecodeA64",[pc,word])]

def cycle (a32 : Bool := false) : List Event := [
  ("SPECycle",[]), ("__UpdateSystemCounter",[]), ("UsingAArch32",[]),
  ((if a32 then "AArch32_PMUCycle" else "AArch64_PMUCycle"),[]), ("__EndCycle",[])]

def retire : List Event :=
  [("PMUEvent",[8]), ("SPEPostExecution",[]), ("AArch64_ExecutingERETInstr",[]),
   ("SSAdvance",[])] ++ cycle false

def initial (m : Mode) (pc : Nat) (a32 : Bool) : World History :=
  match m with
  | .arm => (start pc a32).write .thumb 0
  | _ => start pc a32

def inspect (p : Program) (m : Mode) (pc word : Nat) (a32 : Bool := false) : Observation :=
  observe (run p (script m word) 8 .step [] (initial m pc a32))

/-- A complete successful protected run has the exact same observation in
both raw trees. This transfers all event and operand witnesses below. -/
theorem transfer (m : Mode) (pc word : Nat) (arch : Bool) (final : Nat) (see : Int)
    (calls : List Event) (attempts : List Attempt)
    (h : inspect (checked sail) m pc word arch = .done final see calls attempts) :
    inspect generated m pc word arch = .done final see calls attempts ∧
    inspect sail m pc word arch = .done final see calls attempts := by
  have ok : Covered (run (checked sail) (script m word) 8 .step [] (initial m pc arch)) := by
    unfold inspect at h
    cases e : run (checked sail) (script m word) 8 .step [] (initial m pc arch) <;>
      simp [e, observe] at h <;> trivial
  unfold inspect at *
  rw [correspondence _ _ _ _ _ ok, run_refines sail _ _ _ _ _ ok]
  exact ⟨h,h⟩

theorem ordinary_a64 (pc word : Nat) :
    inspect (checked sail) .normal pc word =
      .done ((pc + 4) % 2^64) (-1) (fetch64 pc ++ attempt pc word ++ retire)
        [(-1,0,word,14,10)] := by rfl'

theorem branch_a64 (pc word target : Nat) :
    inspect (checked sail) (.branch target) pc word =
      .done target (-1) (fetch64 pc ++ attempt pc word ++ retire)
        [(-1,0,word,14,10)] := by rfl'

theorem retry_a64 (pc word : Nat) (next : Int) :
    inspect (checked sail) (.retry next) pc word =
      .done ((pc + 4) % 2^64) next (fetch64 pc ++ attempt pc word ++ attempt pc word ++ retire)
        [(-1,0,word,14,10),(next,0,word,14,10)] := by rfl'

theorem no_third_attempt (pc word : Nat) (next : Int) :
    inspect (checked sail) (.repeatSEE next) pc word =
      .done pc next (fetch64 pc ++ attempt pc word ++ attempt pc word ++
        [("UsingAArch32",[]),("AArch64_UndefinedFault",[])] ++ cycle false)
        [(-1,0,word,14,10),(next,0,word,14,10)] := by rfl'

theorem physical_serror (pc p : Nat) (a32 : Bool) :
    inspect (checked sail) (.serror p) pc 0 a32 =
      .done pc (-1) (interrupt ++ [("UsingAArch32",[]),
        ((if a32 then "AArch32_TakePhysicalSErrorException"
          else "AArch64_TakePhysicalSErrorException"),[p])] ++ cycle a32) [] := by
  cases a32 <;> rfl

theorem uncaught (pc p : Nat) :
    inspect (checked sail) (.other p) pc 0 = .escaped ⟨5,p⟩ interrupt := by rfl

theorem pending (pc word : Nat) :
    inspect (checked sail) .pending pc word = .outside .pending ∧
    inspect generated .pending pc word = .outside .pending := ⟨rfl,rfl⟩

def finalPC : Observation → Option Nat
  | .done pc _ _ _ => some pc
  | _ => none

theorem thumb_boundary :
    inspect (checked sail) .thumb 4096 0x1234 true = .outside .shortPC ∧
    finalPC (inspect sail .thumb 4096 0x1234 true) = some 4098 ∧
    finalPC (inspect generated .thumb 4096 0x1234 true) = some 4100 := ⟨rfl,rfl,rfl⟩

end Paths
end NiuePay.TopControl

