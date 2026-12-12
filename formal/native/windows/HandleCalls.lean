import StackUpdates

namespace Windows

-- Separate handle selection from the rest of the call. This keeps cbv
-- from repeatedly reducing a state with symbolic bytes saved on the stack.
-- Both evaluation rules follow from the same externalCall used for replay.
private def armHandle (regs : Nat) : Option Nat := do
  let .stack sp := getReg regs 31 | none
  guard (sp ≤ 4096)
  guard (sp % 16 = 0)
  let result ← match (getReg regs 0).low 32 with
    | .num 0xfffffff5 => some Val.stdout
    | .num 0xfffffff4 => some Val.stderr
    | .num 0xfffffff6 => some Val.stdin
    | _ => none
  let mask := (2^(136*30)-2^(136*19)) + (2^136-1) * 2^(136*31)
  return setReg (regs &&& mask) 0 result

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in

@[cbv_eval] theorem arm_getStdHandle (entry base : Nat) (code : Nat → Option Insn)
    (data : List (Nat × Nat × Nat)) (ptr : List (Nat × Val)) (cfg : Scenario)
    (s : State) (event : Option Input) :
    externalCall ⟨true, entry, base, code, data, ptr, cfg⟩ s .getStdHandle event =
    (armHandle s.regs).map (fun regs => .inr {s with pc := getReg s.regs 30, regs, lastError := none}) := by
  simp only [externalCall, State.sp, Image.sp, Image.limit, if_true, armHandle,
    Option.bind_eq_bind, Option.pure_def]
  cases getReg s.regs 31 <;> try rfl
  rename_i sp
  by_cases aligned : sp ≤ 4096
  · by_cases addr : sp % 16 = 0
    · simp only [guard, aligned, addr, if_true, Option.pure_def, Option.bind_some]
      split <;> split <;> first | rfl | grind
    · simp only [guard, if_pos aligned, Option.pure_def, Option.bind_some, if_neg addr]
      rfl
  · simp only [guard, if_neg aligned]
    rfl

private def selectorX86 : Val → Option Val
  | .num 0xfffffff5 => some .stdout
  | .num 0xfffffff4 => some .stderr
  | .num 0xfffffff6 => some .stdin
  | _ => none

private def handleX86 (p : Image) (s : State) : Option Result := do
  let sp ← s.sp p
  guard (sp % 16 = 8 ∧ sp + 40 ≤ p.limit)
  let result ← selectorX86 ((getReg s.regs 1).low 32)
  let ret ← load p s (.stack sp) 8
  let mask := (2^136-1)*(2^(136*3)+2^(136*4)+2^(136*5)+2^(136*6)+2^(136*7)+
                          2^(136*12)+2^(136*13)+2^(136*14)+2^(136*15))
  let regs := setReg (setReg (s.regs &&& mask) 0 result) 4 (.stack (sp+8))
  return .inr {s with pc := ret, regs, stack := s.stack.clear sp (sp+40), lastError := none}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
@[cbv_eval] theorem handle_x86 (entry base : Nat) (code : Nat → Option Insn)
    (sections : List (Nat × Nat × Nat)) (pointers : List (Nat × Val))
    (cfg : Scenario) (s : State) (event : Option Input) :
    externalCall ⟨false, entry, base, code, sections, pointers, cfg⟩ s .getStdHandle event =
      handleX86 ⟨false, entry, base, code, sections, pointers, cfg⟩ s := by
  unfold handleX86
  simp only [Option.bind_eq_bind]
  unfold externalCall
  simp only [Option.bind_eq_bind, Bool.false_eq_true, if_false, if_true,
    show ¬ (API.getStdHandle = .readFile ∨ API.getStdHandle = .writeFile) by decide]
  apply Option.bind_congr
  intro sp _
  apply Option.bind_congr
  intro _ _
  unfold selectorX86
  generalize (getReg s.regs 1).low 32 = v
  split <;> split <;> first | rfl | contradiction

end Windows
