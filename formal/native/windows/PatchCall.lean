/- The diagnostic routines pass a pointer into the PE image. The only
   relevant stack locations are the byte count and, on x86-64, the return
   address and OVERLAPPED argument. None overlaps the patched input. -/
import StackPatch

namespace Windows

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def safeHandle (p : Image) (s : State) (cut : Nat) : Bool :=
  (s.sp p).any fun sp => p.arm || below cut (.stack sp) 8

def safeCall (p : Image) (s : State) (cut : Nat) : Bool :=
  (s.sp p).any fun sp =>
    (p.arm || (below cut (.stack sp) 8 && below cut (.stack (sp+40)) 8)) &&
    (match getReg s.regs (if p.arm then 1 else 2) with | .image _ => true | _ => false) &&
    (match getReg s.regs (if p.arm then 3 else 9) with
     | .stack count => below cut (.stack count) 4
     | _ => false)

private theorem bind_result {α : Type} {x : Option α} {f g : α → Option Result}
    {k : Result → Result} (h : ∀ a, f a = (g a).map k) :
    (x >>= f) = (x >>= g).map k := by
  cases x with
  | none => rfl
  | some a => exact h a

private theorem if_result {P : Prop} [Decidable P] {a b c d : Option Result}
    {k : Result → Result} (yes : a = c.map k) (no : b = d.map k) :
    (if P then a else b) = (if P then c else d).map k := by
  split <;> assumption

private theorem bind_at {α : Type} {x : Option α} {a : α} (hx : x = some a)
    {f g : α → Option Result} {k : Result → Result} (h : f a = (g a).map k) :
    (x >>= f) = (x >>= g).map k := by
  rw [hx]; exact h

private theorem handle_result {v : Val} {a b c x y z : Option Result} {k : Result → Result}
    (h₁ : a = x.map k) (h₂ : b = y.map k) (h₃ : c = z.map k) :
    (match v with
     | .num 0xfffffff5 => a
     | .num 0xfffffff4 => b
     | .num 0xfffffff6 => c
     | _ => none) =
    (match v with
     | .num 0xfffffff5 => x
     | .num 0xfffffff4 => y
     | .num 0xfffffff6 => z
     | _ => none).map k := by
  subst a; subst b; subst c
  split <;> rfl

-- The x86-64 branch loads a stack slot, the ARM64 branch reads a register.
private theorem bind_slot {p : Image} {s : State} {cut value addr : Nat}
    {x : Option Val} {f g : Val → Option Result} {k : Result → Result}
    (safe : p.arm = false → below cut (.stack addr) 8 = true)
    (same : ∀ a, f a = (g a).map k) :
    (if p.arm then x >>= f else load p (patch cut value s) (.stack addr) 8 >>= f) =
    (if p.arm then x >>= g else load p s (.stack addr) 8 >>= g).map k := by
  split
  · exact bind_result same
  · rename_i h
    rw [patch_load p s cut value (.stack addr) 8 (safe (by simpa using h))]
    exact bind_result same

theorem patch_exit (p : Image) (s : State) (cut value : Nat) :
    external p (patch cut value s) .exitProcess =
      (external p s .exitProcess).map (patchResult cut value) := by
  apply bind_result; intro sp
  apply bind_result; intro _
  apply bind_result; intro status
  rfl

theorem patch_handle (p : Image) (s : State) (cut value : Nat)
    (ok : safeHandle p s cut = true) :
    external p (patch cut value s) .getStdHandle =
      (external p s .getStdHandle).map (patchResult cut value) := by
  cases eq : s.sp p with
  | none => simp [safeHandle, eq] at ok
  | some sp =>
    have safe (arm : p.arm = false) : below cut (.stack sp) 8 = true := by
      simpa [safeHandle, eq, arm] using ok
    apply bind_at eq
    apply bind_result; intro _
    apply handle_result
    all_goals
      apply bind_result; intro _
      apply bind_slot safe; intro ret
      cases arm : p.arm <;>
        simp only [Image.withoutInput, patch, patchResult, arm, Option.pure_def, Option.map_some,
          Bool.false_eq_true, if_false, if_true, Storage.clear,
          show ¬ (API.getStdHandle = .readFile ∨ API.getStdHandle = .writeFile) by decide,
          Nat.lt_add_of_pos_right (by decide : 0 < 40)]

private theorem image_arg (addr : Val)
    (h : (match addr with | .image _ => true | _ => false) = true) :
    ∃ base, addr = .image base := by
  cases addr <;> first | contradiction | exact ⟨_, rfl⟩

private theorem count_arg (addr : Val) (cut : Nat)
    (h : (match addr with | .stack count => below cut (.stack count) 4 | _ => false) = true) :
    ∃ count, addr = .stack count ∧ below cut (.stack count) 4 = true := by
  cases addr <;> first | contradiction | exact ⟨_, rfl, h⟩

private theorem stack_at {v : Val} {count : Nat} {f g : Nat → Option Result}
    {a b : Option Result} {k : Result → Result} (eq : v = .stack count)
    (h : f count = (g count).map k) :
    (match v with | .stack i => f i | _ => a) =
      (match v with | .stack i => g i | _ => b).map k := by
  subst v; exact h

private theorem after_stack {v : Val} {check : Nat → Option Unit}
    {f g : Unit → Option Result} {k : Result → Result} (h : ∀ u, f u = (g u).map k) :
    (match v with | .stack i => check i >>= f | _ => pure () >>= f) =
      (match v with | .stack i => check i >>= g | _ => pure () >>= g).map k := by
  cases v <;> exact bind_result h

private theorem bind_store {p : Image} {s : State} {cut value count : Nat} {v : Val}
    {f g : State → Option Result} {k : Result → Result} (ok : below cut (.stack count) 4 = true)
    (h : ∀ t, f (patch cut value t) = (g t).map k) :
    (store p s (.stack count) 4 v >>= g).map k =
      (store p (patch cut value s) (.stack count) 4 v >>= f) := by
  rw [patch_store p s cut value (.stack count) 4 v ok]
  cases store p s (.stack count) 4 v with
  | none => rfl
  | some t => exact (h t).symm

-- Factor the scheduling part of externalCall from the continuation that
-- consumes the result and byte count. A successful zero-byte write and
-- a failure can agree on the count while returning different BOOLs.
private def scheduled (cfg : Scenario) (written calls n : Nat)
    (finish : Nat → Val → Option Result) : Option Result :=
  let applyLimit := fun remaining result => finish (min n remaining) result
  let charge := fun remaining result =>
    match cfg.failAfter with
    | some budget =>
      let available := budget - written
      if available = 0 then applyLimit (min remaining available) (.knownLow 32 0)
      else applyLimit (min remaining available) result
    | _ => applyLimit remaining result
  match cfg.writes[calls]? with
  | some (.limit cap) => charge (min cfg.writeLimit cap) .nonzero32
  | some .failure => charge 0 (.knownLow 32 0)
  | none => charge cfg.writeLimit .nonzero32

private theorem same_schedule (cfg : Scenario) (written calls n : Nat)
    (f g : Nat → Val → Option Result) {k : Result → Result}
    (same : ∀ count result, f count result = (g count result).map k) :
    scheduled cfg written calls n f = (scheduled cfg written calls n g).map k := by
  unfold scheduled
  cases cfg.writes[calls]?
  case' some w => cases w
  all_goals cases cfg.failAfter
  all_goals simp only [same]
  all_goals split <;> rfl

private def finish (p : Image) (s : State) (sp count n progress : Nat) (result : Val) :
    Option Result := do
  let handle := getReg s.regs (if p.arm then 0 else 1)
  let addr := getReg s.regs (if p.arm then 1 else 2)
  let mut t := { s with lastError := none, writeCalls := s.writeCalls + 1 }
  let mut data := []
  for i in [:n] do
    let b ← (← load p s (Val.binary .add addr (.num i)) 1).number
    if i < progress then data := b :: data
  if handle = .stdout then t := { t with out := s.out ++ data.reverse }
  else t := { t with err := s.err ++ data.reverse }
  t ← store p t (.stack count) 4 (.num progress)
  let ret ← if p.arm then some (getReg s.regs 30) else load p s (.stack sp) 8
  let mask := if p.arm then (2^(136*30)-2^(136*19)) + (2^136-1) * 2^(136*31)
    else (2^136-1)*(2^(136*3)+2^(136*4)+2^(136*5)+2^(136*6)+2^(136*7)+
                          2^(136*12)+2^(136*13)+2^(136*14)+2^(136*15))
  let regs := setReg (t.regs &&& mask) 0 result
  let regs := if p.arm then regs else setReg regs 4 (.stack (sp+8))
  let mem := if p.arm then t.stack else t.stack.clear sp (sp+48)
  return .inr { t with pc := ret, regs, stack := mem }

private theorem patch_write (p : Image) (s : State) (cut value : Nat)
    (ok : safeCall p s cut = true) :
    externalCall p (patch cut value s) .writeFile none =
      (externalCall p s .writeFile none).map (patchResult cut value) := by
  cases eq : s.sp p with
  | none => simp [safeCall, eq] at ok
  | some sp =>
    simp only [safeCall, eq, Option.any_some, Bool.and_eq_true, Bool.or_eq_true] at ok
    obtain ⟨⟨arm, buffer⟩, output⟩ := ok
    obtain ⟨base, hb⟩ := image_arg _ buffer
    obtain ⟨count, hc, le⟩ := count_arg _ _ output
    have safe (x86 : p.arm = false) :
        below cut (.stack sp) 8 = true ∧ below cut (.stack (sp+40)) 8 = true := by
      simpa [x86] using arm
    apply bind_at eq
    apply bind_result; intro _
    apply bind_result; intro n
    apply bind_result; intro _
    apply bind_slot (fun h => (safe h).2)
    intro overlapped
    apply bind_result; intro _
    apply stack_at hc
    apply bind_result; intro _
    apply after_stack; intro _
    apply bind_result; intro _
    apply same_schedule p.scenario (s.out.length + s.err.length) s.writeCalls n
      (finish p (patch cut value s) sp count n) (finish p s sp count n)
    intro num status
    simp only [finish, show (patch cut value s).regs = s.regs from rfl, hb]
    apply bind_result; intro data
    apply if_result
    all_goals
      apply bind_result; intro _
      symm; apply bind_store (value := value) le; intro t
      apply bind_slot (fun h => (safe h).1)
      intro ret
      cases p.arm <;>
        simp only [patch, patchResult, Option.pure_def, Option.map_some,
          Bool.false_eq_true, if_false, if_true, Storage.clear,
          Nat.lt_add_of_pos_right (by decide : 0 < 48)]

theorem patch_call (p : Image) (s : State) (cut value : Nat) (ok : safeCall p s cut = true) :
    external p (patch cut value s) .writeFile =
      (external p s .writeFile).map (patchResult cut value) :=
  patch_write p.withoutInput s cut value ok

end Windows
