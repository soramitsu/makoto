import audit.NativeProof.RuntimeTrace
import audit.NativeProof.RuntimeEval
import audit.NativeProof.RuntimeEntrySource

/-! Proof-producing execution of the contract-disabled kernel fragment. Gas
counts Rust's statement ticks and pre-head loop ticks; depth counts active
function invocations. Height bounds recursion in the independent evaluator. -/
namespace NativeProof.RuntimeMachine
open CoreExec TypeErasure RuntimeFrame RuntimeTrace RuntimeControl

inductive Receipt (proof : Exit → Type) where
  | normal (s : Slots) (remaining : Nat) (ran : proof (.normal s))
  | returned (v : Value) (s : Slots) (remaining : Nat) (ran : proof (.returned v s))

def tick (left : Nat) : Option Nat := (RuntimeEntry.step 0 left).map (left - ·)
def enter (left : Nat) : Option Nat := (RuntimeEntry.enter 0 left).map (left - ·)

theorem tick_complement (used limit : Nat) (h : used ≤ limit) :
    (RuntimeEntry.step used limit).map (limit - ·) = tick (limit - used) := by
  unfold RuntimeEntry.step tick RuntimeEntry.step
  split <;> split <;> simp_all <;> omega

theorem depth_complement (used limit : Nat) :
    (RuntimeEntry.enter used limit).map (limit - ·) = enter (limit - used) := by
  unfold RuntimeEntry.enter enter RuntimeEntry.enter
  split <;> split <;> simp_all <;> omega

theorem tick_mutant (n : Nat) : RuntimeEntry.step n (n+1) = some (n+1) ∧
    RuntimeEntry.wrongStep n (n+1) = none := by simp [RuntimeEntry.step,RuntimeEntry.wrongStep]

theorem counter_bounds (used depth : Nat) (h : used ≤ RuntimeEntry.maxSteps) (d : depth ≤ RuntimeEntry.maxDepth) :
    used+1 < 2^64 ∧ depth+1 < 2^32 := by
  unfold RuntimeEntry.maxSteps at h
  unfold RuntimeEntry.maxDepth at d
  omega

private def test (s : Slots) (o : TOp) : Option { b : Bool // o.typed (read s) = some (.flag b) } :=
  match o.typed (read s) with
  | some (.flag b) => some ⟨b,rfl⟩
  | _ => none

mutual
  def block (p : Program) : Nat → Nat → Nat → (body : List TStmt) → (s : Slots) →
      Option (Receipt (Block p body s))
    | 0, _, _, _, _ => none
    | _+1, _, gas, [], s => some (.normal s gas .empty)
    | k+1, depth, gas, a::rest, s => do
      let remaining ← tick gas
      match ← action p k depth remaining a s with
      | .returned v t g ran => return .returned v t g (.early ran)
      | .normal t g ran =>
        match ← block p k depth g rest t with
        | .normal u g' tail => return .normal u g' (.next ran tail)
        | .returned v u g' tail => return .returned v u g' (.next ran tail)

  def action (p : Program) : Nat → Nat → Nat → (stmt : TStmt) → (s : Slots) →
      Option (Receipt (Action p stmt s))
    | 0, _, _, _, _ => none
    | _+1, _, g, .letv d e, s => do
      let ⟨v,hv⟩ ← RuntimeEval.eval s e
      let ⟨t,ht⟩ ← RuntimeEval.returned (put s d v)
      return .normal t g (.letv hv ht)
    | _+1, _, g, .assign place o, s => do
      let ⟨v,hv⟩ ← RuntimeEval.returned (o.typed (read s))
      let ⟨t,ht⟩ ← RuntimeEval.returned (writeAt s place v)
      return .normal t g (.assign hv ht)
    | _+1, _, g, .bounds d o place, s =>
      match ho : o.typed (read s), hp : atPlace s place with
      | some (.number _ i), some (.words ns) => do
          let ⟨t,ht⟩ ← RuntimeEval.returned (storeBounds s d i ns.length)
          return .normal t g (.bounds ho hp ht)
      | _, _ => none
    | k+1, depth, g, .branch o yes no, s => do
      let ⟨b,hb⟩ ← test s o
      match ← block p k depth g (if b then yes else no) s with
      | .normal t g' ran => return .normal t g' (.branch hb ran)
      | .returned v t g' ran => return .returned v t g' (.branch hb ran)
    | k+1, depth, g, .loop h o b, s => do
      match ← loop p k depth g h o b s with
      | .normal t g' ran => return .normal t g' (.loop ran)
      | .returned v t g' ran => return .returned v t g' (.loop ran)
    | _+1, _, g, .ret o, s => do
      let ⟨v,hv⟩ ← RuntimeEval.returned (o.typed (read s))
      return .returned v s g (.ret hv)
    | k+1, depth, g, .call d id args, s => do
      let ⟨f,found⟩ ← RuntimeEval.returned (p id)
      let ⟨params,inputs⟩ ← RuntimeEval.returned (args.mapM (input s))
      let inner ← enter depth
      if fits : params.length ≤ f.locals.length then
        match ← block p k inner g f.body (setup f.locals.length params) with
        | .normal _ _ _ => none
        | .returned v finals g' body =>
          let ⟨post,copy⟩ ← RuntimeEval.returned (copyOut finals args.length 0 s args)
          let ⟨t,dest⟩ ← RuntimeEval.returned (put post d v)
          return .normal t g' (.call found inputs fits body copy dest)
      else none

  def loop (p : Program) : Nat → Nat → Nat → (h : List TStmt) → (o : TOp) → (b : List TStmt) →
      (s : Slots) → Option (Receipt (Iter p h o b s))
    | 0, _, _, _, _, _, _ => none
    | k+1, depth, g, h, o, b, s => do
      let remaining ← tick g
      match ← block p k depth remaining h s with
      | .returned v t g' ran => return .returned v t g' (.headReturn ran)
      | .normal mid g' head =>
        match obs : o.typed (read mid) with
        | some (.flag false) => return .normal mid g' (.stop head obs)
        | some (.flag true) =>
          match ← block p k depth g' b mid with
          | .returned v t g'' body => return .returned v t g'' (.bodyReturn head obs body)
          | .normal next g'' body =>
            match ← loop p k depth g'' h o b next with
            | .normal t ga rest => return .normal t ga (.more head obs body rest)
            | .returned v t ga rest => return .returned v t ga (.more head obs body rest)
        | _ => none
end

/-- Harness argument checking for this executable fragment, whose parameters
are all nonghost. Validated parameter locals form the prefix of the frame. -/
def admitted (f : TypedFn) (params : List Value) : Bool :=
  params.length == f.signature.params.length &&
    (params.zip f.signature.params).all (fun (v, _, ty) => RuntimeEval.hasType v ty)

structure Report where
  verdict : Bool
  mutableArg : Option Value
  steps : Nat
  deriving DecidableEq

private def referent (f : TypedFn) (finals : Slots) (args : Nat) (watch : Option Nat) : Option Value := do
  let i ← watch
  let (.mutable, _) ← f.signature.params[i]? | none
  finalParam finals args i

/-- A successful Boolean result supplies the verdict, optional mutable
argument and exact number of statement and loop ticks. -/
def invoke (p : Program) (height depth gas id : Nat) (params : List Value) (watch : Option Nat) :
    Option Report := do
  let f ← p id
  let inner ← enter depth
  if params.length ≤ f.locals.length ∧ admitted f params then
    match ← block p height inner gas f.body (setup f.locals.length params) with
    | .returned (.flag v) finals remaining _ =>
      return ⟨v, referent f finals params.length watch, gas - remaining⟩
    | _ => none
  else none

theorem invoke_sound (p : Program) (height depth gas id : Nat) (params : List Value) (watch : Option Nat)
    (r : Report) (computed : invoke p height depth gas id params watch = some r) (yes : r.verdict = true) :
    ∃ fuel, observe (erased p) fuel id (params.map Value.erase) none = some (.flag true, none) := by
  cases h : p id with
  | none => simp [invoke,h] at computed
  | some f =>
    cases d : enter depth with
    | none => simp [invoke,h,d] at computed
    | some inner =>
      by_cases bound : params.length ≤ f.locals.length ∧ admitted f params
      · cases path : block p height inner gas f.body (setup f.locals.length params) with
        | none => simp [invoke,h,d,bound,path] at computed
        | some result =>
          cases result with
          | normal s g tr => simp [invoke,h,d,bound,path] at computed
          | returned v s g tr =>
            cases v with
            | words _ | number _ _ => simp [invoke,h,d,bound,path] at computed
            | flag b =>
              simp [invoke,h,d,bound,path] at computed
              subst r
              cases yes
              exact acceptance p id f params s h bound.1 tr
      · simp [invoke,h,d,bound] at computed

end NativeProof.RuntimeMachine
