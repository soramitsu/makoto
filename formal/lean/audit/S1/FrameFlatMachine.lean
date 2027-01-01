import FrameFlatCode
import FrameRawProjection

/-! The loop of toolchain/interp/int_exec.mkt::run_frames for kernel
    functions with contracts disabled. A frame keeps its function, one
    position in its code, its slots and what its return owes to the caller.
    There is no stack of continuations. One step is one pass of the loop.
    What a step does with the slots is a parameter. Here they hold values.
    FrameFlatStorage supplies the reference counted blocks. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

structure Point (σ : Type) where
  fn : Nat
  pc : Nat
  slots : σ
  link : Cursor.Link

inductive State (σ ν : Type) where
  | active (ticks : Nat) (frames : List (Point σ))
  | returned (ticks : Nat) (v : ν) (slots : σ)

structure World (η σ ν : Type) where
  heap : η
  state : State σ ν

/-- The slot operations of a pass. `plain` executes a statement that stays
    in its frame and sees the slots of the waiting frames. `settle` moves
    the lent parameters back and stores the result last. -/
structure Ops (η σ ν : Type) where
  plain : η → List σ → σ → TStmt → Option (η × σ)
  test : η → σ → TOp → Option Bool
  fetch : σ → TOp → Option ν
  lend : σ → List TArg → Option (σ × List ν × Cursor.Roots)
  fresh : Nat → List ν → σ
  settle : σ → σ → Cursor.Roots → Nat → ν → Option σ

section
variable {η σ ν : Type} (ops : Ops η σ ν) (p : Program)

/-- The first frame of a run has no caller. Its slots stay in place. -/
def resume (h : η) (n : Nat) (s : σ) (l : Cursor.Link) (rest : List (Point σ)) (v : ν) :
    Option (World η σ ν) :=
  match l.pending,rest with
  | none,_ => some ⟨h,.returned n v s⟩
  | some _,[] => none
  | some r,caller::rest => do
    let t ← ops.settle s caller.slots r.writeback r.dst v
    return ⟨h,.active n ({caller with slots := t} :: rest)⟩

/-- The position is already past the word of the statement. -/
def statement (c : List Word) (h : η) (n : Nat) (id pc : Nat) (s : σ) (l : Cursor.Link)
    (rest : List (Point σ)) : TStmt → Option (World η σ ν)
  | .branch o _ _ => do
    let .target other ← c[pc]? | none
    let b ← ops.test h s o
    return ⟨h,.active n (⟨id,if b then pc+1 else other,s,l⟩ :: rest)⟩
  | .loop _ _ _ => some ⟨h,.active n (⟨id,pc,s,l⟩ :: rest)⟩
  | .call d callee args => do
    let f ← p callee
    guard (args.length = f.signature.params.length)
    let (t,xs,roots) ← ops.lend s args
    guard (xs.length ≤ f.locals.length)
    guard (rest.length + 1 < maxDepth)
    return ⟨h,.active n (⟨callee,0,ops.fresh f.locals.length xs,⟨xs.length,some ⟨d,roots⟩⟩⟩ ::
      ⟨id,pc,t,l⟩ :: rest)⟩
  | .ret o => do
    let v ← ops.fetch s o
    resume ops h n s l rest v
  | a => do
    let (h',t) ← ops.plain h (rest.map Point.slots) s a
    return ⟨h',.active n (⟨id,pc,t,l⟩ :: rest)⟩

/-- A word outside the code, a bare target and the last word stop the run. -/
def pass (c : List Word) (h : η) (n : Nat) (id pc : Nat) (s : σ) (l : Cursor.Link)
    (rest : List (Point σ)) : Option Word → Option (World η σ ν)
  | some (.jump t) => some ⟨h,.active n (⟨id,t,s,l⟩ :: rest)⟩
  | some .top => do
    let m ← RuntimeEntry.step n maxSteps
    return ⟨h,.active m (⟨id,pc+2,s,l⟩ :: rest)⟩
  | some (.test o) => do
    let b ← ops.test h s o
    let .target out ← c[pc+1]? | none
    return ⟨h,.active n (⟨id,if b then pc+2 else out,s,l⟩ :: rest)⟩
  | some (.run a) => do
    let m ← RuntimeEntry.step n maxSteps
    statement ops p c h m id (pc+1) s l rest a
  | _ => none

def step : World η σ ν → Option (World η σ ν)
  | ⟨h,.active n (⟨id,pc,s,l⟩ :: rest)⟩ => do
    let f ← p id
    pass ops p (code f) h n id pc s l rest (code f)[pc]?
  | _ => none

def run : Nat → World η σ ν → Option (World η σ ν)
  | _, ⟨h,.returned n v s⟩ => some ⟨h,.returned n v s⟩
  | 0, ⟨_,.active _ _⟩ => none
  | fuel+1, ⟨h,.active n frames⟩ => do run fuel (← step ops p ⟨h,.active n frames⟩)

end

variable {η σ ν : Type} {ops : Ops η σ ν} {p : Program} {x w : World η σ ν}

theorem longer {fuel : Nat} (ran : run ops p fuel x = some w) (extra : Nat) :
    run ops p (fuel+extra) x = some w := by
  induction fuel generalizing x with
  | zero =>
    rcases x with ⟨h,st⟩
    cases st with
    | active => cases ran
    | returned => cases extra <;> exact ran
  | succ fuel ih =>
    rw [Nat.succ_add]
    rcases x with ⟨h,st⟩
    cases st with
    | returned => exact ran
    | active n frames =>
      simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran ⊢
      obtain ⟨y,moved,done⟩ := ran
      exact ⟨y,moved,ih done⟩

/-- A run ends in one way only, whatever the allowance of passes. -/
theorem unique {a b : Nat} {v : World η σ ν} (first : run ops p a x = some v)
    (second : run ops p b x = some w) : v = w := by
  have later := longer second a
  rw [Nat.add_comm] at later
  exact Option.some.inj ((longer first b).symm.trans later)

theorem blocked (stuck : step ops p x = none) (live : ∃ h n frames, x = ⟨h,.active n frames⟩)
    (fuel : Nat) : run ops p fuel x = none := by
  obtain ⟨h,n,frames,rfl⟩ := live
  cases fuel with
  | zero => rfl
  | succ fuel => simp [run,stuck]

/-! Slots that hold values. -/

def plain (s : Slots) : TStmt → Option Slots
  | .letv d e => do
    let v ← Raw.value s e
    put s d v
  | .assign pl o => do
    let v ← o.typed (read s)
    writeAt s pl v
  | .bounds d o pl => do
    let i ← Cursor.index s o
    let n ← Cursor.length s pl
    storeBounds s d i n
  | _ => none

def settle (finals caller : Slots) (roots : Cursor.Roots) (d : Nat) (v : Value) :
    Option Slots := do
  let post ← Cursor.writeRoots finals caller roots
  put post d v

def values : Ops Unit Slots Value where
  plain _ _ s a := (plain s a).map fun t => ((),t)
  test _ s o := Cursor.flag s o
  fetch s o := o.typed (read s)
  lend s args := (Cursor.bind s 0 args).map fun b => (b.slots,b.params,b.roots)
  fresh := setup
  settle := settle

def enter (id : Nat) (f : TypedFn) (args : List Value) : World Unit Slots Value :=
  ⟨(),.active 0 [⟨id,0,setup f.locals.length args,⟨args.length,none⟩⟩]⟩

run_cmd do
  checkNativeProofAxioms ``longer
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``blocked

end NativeProof.Frames.Flat
