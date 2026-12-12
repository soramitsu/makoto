/- Relate an external call after an arbitrary output prefix to the same
   call in a fresh trace. The statement uses the machine's external function
   directly, including rejected calls, stack checks and buffer accesses. -/
import WriteTrace

namespace Windows

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

-- Lift an equality through shared guards and operands. A rejected operation
-- leaves both executions without a result.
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

private theorem bind_if {α : Type} {P : Prop} [Decidable P] {x y : Option α}
    {f g : α → Option Result} {k : Result → Result}
    (h : ∀ a, f a = (g a).map k) :
    (if P then x >>= f else y >>= f) = (if P then x >>= g else y >>= g).map k := by
  split <;> exact bind_result h

private theorem stack_result {v : Val} {f g : Nat → Option Result} {a b : Option Result}
    {k : Result → Result} (stack : ∀ i, f i = (g i).map k) (rest : a = b.map k) :
    (match v with | .stack i => f i | _ => a) =
      (match v with | .stack i => g i | _ => b).map k := by
  cases v <;> first | assumption | apply stack

private theorem after_stack {v : Val} {check : Nat → Option Unit}
    {f g : Unit → Option Result} {k : Result → Result} (h : ∀ u, f u = (g u).map k) :
    (match v with | .stack i => check i >>= f | _ => pure () >>= f) =
      (match v with | .stack i => check i >>= g | _ => pure () >>= g).map k := by
  cases v <;> exact bind_result h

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

private theorem normalize {f g : Nat → Val → Option Result} {k : Result → Result}
    (cfg : Scenario) (s : State) (out : List Nat) (calls n : Nat)
    (ho : s.out = []) (hc : s.writeCalls = 0) (le : n ≤ 4096)
    (same : ∀ count result, f count result = (g count result).map k) :
    scheduled cfg ((s.prepend out calls).out.length + (s.prepend out calls).err.length)
      (s.prepend out calls).writeCalls n f =
    (scheduled (writeCfg (writeReply cfg (out.length + s.err.length) calls n))
      (s.out.length + s.err.length) s.writeCalls n g).map k := by
  simp only [State.prepend, ho, hc, List.append_nil, List.length_nil, Nat.add_zero]
  unfold scheduled writeReply
  cases cfg.writes[calls]?
  case' some w => cases w
  all_goals cases cfg.failAfter
  all_goals simp [writeCfg, same]
  all_goals try split <;> simp_all
  all_goals congr 2 <;> omega

-- This continuation must match externalCall by definitional equality when
-- applying normalize below. Buffer validation still reads every requested
-- byte, including those beyond the accepted prefix.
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

private theorem store_stack {p : Image} {s t : State} {count num : Nat}
    {f g : State → Option Result} {k : Result → Result}
    (h : f {s with stack := s.stack.put count 4 (.num num)} =
      (g {t with stack := t.stack.put count 4 (.num num)}).map k) :
    (store p s (.stack count) 4 (.num num) >>= f) =
      (store p t (.stack count) 4 (.num num) >>= g).map k := by
  by_cases ok : count + 4 ≤ p.limit <;> simp [store, guard, ok, h] <;> rfl

theorem stdout_prepend (p : Image) (cfg : Scenario) (s : State) (out : List Nat)
    (calls : Nat) (api : API) (ha : api = .getStdHandle ∨ api = .exitProcess) :
    external {p with scenario := cfg} (s.prepend out calls) api =
      (external p s api).map (prependResult out calls) := by
  rcases ha with rfl | rfl
  · apply bind_result; intro sp
    apply bind_result; intro _
    apply handle_result
    all_goals apply bind_result; intro _; apply bind_if; intro ret; rfl
  · apply bind_result; intro sp
    apply bind_result; intro _
    apply bind_result; intro status
    rfl

-- Count bytes already on stderr as well as the supplied stdout prefix.
private theorem write_prepend_history (p : Image) (cfg : Scenario) (s : State) (out : List Nat)
    (calls n : Nat) (ho : s.out = []) (hc : s.writeCalls = 0)
    (size : writeSize p s = some n) (le : n ≤ 4096) :
    external {p with scenario := cfg} (s.prepend out calls) .writeFile =
      (external {p with scenario := writeCfg (writeReply cfg (out.length + s.err.length) calls n)}
        s .writeFile).map (prependResult out calls) := by
  apply bind_result; intro sp
  apply bind_result; intro _
  -- Fix the byte count before comparing the two effective schedules.
  apply bind_at size
  apply bind_result; intro _
  apply bind_if; intro overlapped
  apply bind_result; intro _
  apply stack_result
  case rest => rfl
  intro count
  apply bind_result; intro _
  apply after_stack; intro _
  apply bind_result; intro _
  apply normalize (k := prependResult out calls)
    (f := finish p (s.prepend out calls) sp count n) (g := finish p s sp count n)
    cfg s out calls n ho hc le
  intro num status
  apply bind_result; intro data
  apply if_result
  all_goals
    apply bind_result; intro _
    apply store_stack
    apply bind_if; intro ret
    simp only [State.prepend, prependResult, Option.pure_def, Option.map_some,
      Nat.add_assoc, List.append_assoc]

theorem write_prepend (p : Image) (cfg : Scenario) (s : State) (out : List Nat)
    (calls n : Nat) (ho : s.out = []) (he : s.err = []) (hc : s.writeCalls = 0)
    (size : writeSize p s = some n) (le : n ≤ 4096) :
    external {p with scenario := cfg} (s.prepend out calls) .writeFile =
      (external {p with scenario := writeCfg (writeReply cfg out.length calls n)}
        s .writeFile).map (prependResult out calls) := by
  simpa only [he, List.length_nil, Nat.add_zero] using
    write_prepend_history p cfg s out calls n ho hc size le

theorem write_prepend_calls (p : Image) (cfg : Scenario) (s : State) (calls n : Nat)
    (ho : s.out = []) (hc : s.writeCalls = 0) (size : writeSize p s = some n) (le : n ≤ 4096) :
    external {p with scenario := cfg} (s.prepend [] calls) .writeFile =
      (external {p with scenario := writeCfg (writeReply cfg s.err.length calls n)}
        s .writeFile).map (prependResult [] calls) := by
  simpa only [List.length_nil, Nat.zero_add] using
    write_prepend_history p cfg s [] calls n ho hc size le

end Windows
