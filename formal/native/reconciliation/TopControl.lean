import Init

/-! Open semantics of the Arm Sail fetch wrappers and their generated control trees.
The answer environment is local to a function. Calls can change every register,
SEE and an arbitrary additional state, including an observer trace. -/
namespace NiuePay.TopControl
set_option autoImplicit false

inductive Proc
  | step | top | cycle | instruction | termination | fetch | condition | details
  | decode | attempt | a64 | a32 | t16 | t32
  deriving DecidableEq

inductive Op
  | inner (name : Proc)
  | outer (symbol : String)

inductive Reg
  | nrw | thumb | it | btype | enc | opcode | cond | advanceIT | advanceSS
  | taken | exclusive | branch | pc | guarded | btypeNext | edesr | magic | present
  deriving DecidableEq

structure World (α : Type) where
  reg : Reg → Nat
  see : Int
  aux : α

variable {α β : Type}

def World.write (w : World α) (r : Reg) (v : Nat) : World α :=
  {w with reg := fun s => if s = r then v else w.reg s}

structure Fault where
  kind : Nat
  payload : Nat
  deriving DecidableEq

inductive Boundary
  | depth | total | pending | shortPC | helper | contract
  deriving DecidableEq

inductive Outcome (α : Type)
  | ok (w : World α) (fst snd : Nat)
  | thrown (w : World α) (error : Fault)
  | stop (w : World α)
  | outside (reason : Boundary)

def Covered : Outcome α → Prop
  | .outside _ => False
  | _ => True

structure Frame (α : Type) where
  world : World α
  args : List Nat
  answers : List (Nat × Nat) := []
  fault : Fault := ⟨0, 0⟩

inductive Term
  | lit (n : Nat)
  | reg (r : Reg)
  | arg (i : Nat)
  | answer (i field : Nat)
  | tag | payload
  | eq (x y : Term)
  | lt (x y : Term)
  | cat (x y : Term)
  | slice (width shift : Nat) (x : Term)
  | add32 (x y : Term)
  | add64 (x y : Term)
  | pipe (x : Term)

def val (f : Frame α) : Term → Nat
  | .lit n => n
  | .reg r => f.world.reg r
  | .arg i => f.args[i]?.getD 0
  | .answer i field =>
    let result := f.answers[i]?.getD (0,0)
    if field = 0 then result.1 else result.2
  | .tag => f.fault.kind
  | .payload => f.fault.payload
  | .eq x y => if val f x = val f y then 1 else 0
  | .lt x y => if val f x < val f y then 1 else 0
  | .cat x y => val f x * 65536 + val f y
  | .slice width shift x => (val f x / 2^shift) % 2^width
  | .add32 x y => (val f x + val f y) % 2^32
  | .add64 x y => (val f x + val f y) % 2^64
  | .pipe x => val f x ||| 2^25

inductive Tree
  | ret (x y : Term)
  | propagate
  | stop
  | outside (reason : Boundary)
  | reset (next : Tree)
  | write (r : Reg) (x : Term) (next : Tree)
  | test (cond : Term) (yes no : Tree)
  | call (op : Op) (args : List Term) (normal raised : Tree)
  | advance (fixedFour : Bool) (next : Tree)
  | unmatched (next : Tree)
  | discard (afterCopy : Tree)

abbrev Program := Proc → Tree
abbrev Handler (α : Type) := String → List Nat → World α → Outcome α
abbrev Invoke (α : Type) := Op → List Nat → World α → Outcome α

def increment (fixedFour : Bool) (w : World α) : World α :=
  let n := if fixedFour then 4 else if w.reg .enc = 2 then 2 else 4
  w.write .pc ((w.reg .pc + n) % 2^64)

/-- The unmatched Sail path propagates. A read of an uninitialized C unit is
outside this semantics, even if the rest of that C path would ignore it. -/
def eval (invoke : Invoke α) : Tree → Frame α → Outcome α
  | .ret a b, f => .ok f.world (val f a) (val f b)
  | .propagate, f => .thrown f.world f.fault
  | .stop, f => .stop f.world
  | .outside reason, _ => .outside reason
  | .reset t, f => eval invoke t {f with world.see := -1}
  | .write r x t, f => eval invoke t {f with world := f.world.write r (val f x)}
  | .test x y n, f => if val f x = 0 then eval invoke n f else eval invoke y f
  | .call op args y n, f =>
    match invoke op (args.map (val f)) f.world with
    | .ok w a b => eval invoke y {f with world := w, answers := f.answers ++ [(a,b)]}
    | .thrown w e => eval invoke n {f with world := w, fault := e}
    | .stop w => .stop w
    | .outside why => .outside why
  | .advance b t, f => eval invoke t {f with world := increment b f.world}
  | .unmatched t, f => eval invoke t f
  | .discard _, _ => .outside .pending

/-- This is an execution guard. A program may contain these paths, and only
runs actually taking one encounter the additional boundary. -/
def guard : Tree → Tree
  | .ret x y => .ret x y
  | .propagate => .propagate
  | .stop => .stop
  | .outside why => .outside why
  | .reset t => .reset (guard t)
  | .write r x t => .write r x (guard t)
  | .test x y n => .test x (guard y) (guard n)
  | .call op args y n => .call op args (guard y) (guard n)
  | .advance _ t => .test (.eq (.reg .enc) (.lit 2)) (.outside .shortPC)
      (.advance true (guard t))
  | .unmatched _ | .discard _ => .outside .pending

def Refines (protectedResult actual : Outcome α) : Prop :=
  Covered protectedResult → actual = protectedResult

theorem eval_refines {safe raw : Invoke α}
    (sim : ∀ op args w, Refines (safe op args w) (raw op args w))
    (t : Tree) (f : Frame α) :
    Refines (eval safe (guard t) f) (eval raw t f) := by
  induction t generalizing f with
  | ret | propagate | stop | outside | unmatched | discard =>
    simp [Refines, guard, eval, Covered]
  | reset _ ih | write _ _ _ ih =>
    simp only [guard, eval]
    apply ih
  | test x y n ih jh =>
    simp only [guard, eval]
    split
    · apply jh
    · apply ih
  | call op args y n ih jh =>
    simp only [guard, eval]
    have h := sim op (args.map (val f)) f.world
    unfold Refines at h
    cases he : safe op (args.map (val f)) f.world with
    | ok w a b =>
      rw [he] at h
      rw [h trivial]
      apply ih
    | thrown w e =>
      rw [he] at h
      rw [h trivial]
      apply jh
    | stop w =>
      rw [he] at h
      rw [h trivial]
      exact fun _ => rfl
    | outside why => exact fun h => False.elim h
  | advance b t ih =>
    by_cases h : f.world.reg .enc = 2
    · simp [Refines, guard, eval, val, h, Covered]
    · have e : increment b f.world = increment true f.world := by
        cases b <;> simp [increment, h]
      simp only [guard, eval, val, h, if_false, if_true, e]
      apply ih

def run (p : Program) (ext : Handler α) :
    Nat → Proc → List Nat → World α → Outcome α
  | 0, _, _, _ => .outside .depth
  | fuel+1, proc, args, world =>
    eval (fun op => match op with
        | .inner callee => run p ext fuel callee
        | .outer name => ext name)
      (p proc) {world, args}

def checked (p : Program) : Program := fun proc => guard (p proc)

theorem run_refines (p : Program) (ext : Handler α) (fuel : Nat)
    (proc : Proc) (args : List Nat) (w : World α) :
    Refines (run (checked p) ext fuel proc args w) (run p ext fuel proc args w) := by
  induction fuel generalizing proc args w with
  | zero => exact fun _ => rfl
  | succ fuel ih =>
    simp only [run, checked]
    apply eval_refines
    intro op xs v
    cases op with
    | inner name => exact ih name xs v
    | outer name => exact fun _ => rfl

theorem agree {s c : Program} (same : checked c = checked s) (ext : Handler α)
    (fuel : Nat) (proc : Proc) (args : List Nat) (w : World α)
    (ok : Covered (run (checked s) ext fuel proc args w)) :
    run c ext fuel proc args w = run s ext fuel proc args w := by
  have hc := run_refines c ext fuel proc args w
  rw [same] at hc
  exact (hc ok).trans ((run_refines s ext fuel proc args w ok).symm)

/-- Scattered dispatch returns the selected SEE and an arbitrary body/throw
description. The continuation sees the precise PC and opcode on each attempt. -/
abbrev Decode (β : Type) := Bool → String → Nat → Int → Int × β
abbrev Resume (α β : Type) := String → Nat → Nat → β → World α → Outcome α

def instructionSet : String → Option String
  | "__DecodeA64" => some "A64"
  | "__DecodeA32" => some "A32"
  | "__DecodeT32" => some "T32"
  | "__DecodeT16" => some "T16"
  | _ => none

def link (decode : Decode β) (resumeBody : Resume α β)
    (other : Handler α) (c : Bool) : Handler α :=
  fun symbol args w =>
    match instructionSet symbol with
    | none => other symbol args w
    | some isa =>
      match args with
      | [pc,word] =>
        let choice := decode c isa word w.see
        resumeBody isa pc word choice.2 {w with see := choice.1}
      | _ => .outside .contract

theorem linked_agree {s c : Program} (same : checked c = checked s)
    (decode : Decode β) (deq : ∀ isa word see, decode true isa word see = decode false isa word see)
    (body : Resume α β) (other : Handler α) (fuel : Nat) (proc : Proc)
    (args : List Nat) (w : World α)
    (ok : Covered (run (checked s) (link decode body other false) fuel proc args w)) :
    run c (link decode body other true) fuel proc args w =
    run s (link decode body other false) fuel proc args w := by
  have hd : decode true = decode false := by
    funext isa word see
    exact deq isa word see
  have hl : link decode body other true = link decode body other false := by
    unfold link
    rw [hd]
  rw [hl]
  exact agree same _ _ _ _ _ ok

example : (increment true (α := Unit) ⟨fun _ => 2, 0, ()⟩).reg .pc = 6 := by decide
example : (increment false (α := Unit) ⟨fun _ => 2, 0, ()⟩).reg .pc = 4 := by decide

end NiuePay.TopControl

