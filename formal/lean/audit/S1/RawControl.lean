import SchemaSyntax

/-! The structured Core control interface. Dynamic values are supplied by a
    data interpreter, never by an alternative syntax tree or a jump target. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Block := List Stmt

inductive Phase where | top | head | body
  deriving DecidableEq

structure Loop where
  site : Nat
  head : Block
  cond : Operand
  invariants : List Clause
  decreases : List Spec
  body : Block

inductive Cont (C : Type) where
  | block (code : C)
  | loop (l : Loop) (phase : Phase) (first : Bool)

abbrev Spine (C : Type) := List (Cont C)

structure Frame (C : Type) where
  fid : Nat
  stack : Spine C
  waited : Bool := false
  unlock : Bool := false

structure Config (C : Type) where
  live : Frame C
  saved : List (Frame C) := []
  ticks : Nat := 0

inductive Trap where
  | steps | depth | bounds | variant | unreachable | leaf | badArm | missingReturn
  | unknownCallee | badJump | badHead
  deriving DecidableEq, Repr

inductive Mark where
  | next | loop | enter | call | ret | brk | cont | yield | pop | wait | descend | fail
  deriving DecidableEq, Repr

inductive Status where
  | running | switched | returned | abort (why : Trap)
  deriving DecidableEq, Repr

structure Event (C : Type) where
  mark : Mark
  status : Status
  state : Config C

structure Budget where
  steps : Nat
  depth : Nat

/-- One answer from the primitive interpreter. Dynamic phases only use the
    fields appropriate to their opcode. -/
structure Advice where
  condition : Bool := false
  arm : Nat := 0
  valid : Bool := true
  failed : Bool := false
  moreTasks : Bool := false
  switches : Bool := false
  folded : Bool := false

inductive Op where
  | next | enter (code : Block) | loop (l : Loop) | jump (d : Nat) (leave : Bool)
  | call (fid : Nat) (lock fold : Bool) (code : Block) | ret | switch | fault (why : Trap)

def atom (a : Advice) : Op := if a.failed then .fault .leaf else .next

def invoke (p : Program) (a : Advice) (fid : Nat) (lock : Bool) : Op :=
  if a.failed then .fault .leaf else
  match p.fns[fid]? with
  | none => .fault .unknownCallee
  | some f =>
    match f.body with
    | some code => .call fid lock a.folded code
    | none => if a.switches then .switch else .next

/-- All constructors of executable Core. In particular the branch payload and
    loop target come from the actual statement. -/
def plan (p : Program) (a : Advice) (s : Stmt) : Op :=
  match s.kind with
  | .Let .. | .Assign .. | .Ghost .. | .Drop .. => atom a
  | .BoundsCheck .. | .RangeCheck .. => if a.valid then atom a else .fault .bounds
  | .VariantCheck .. => if a.valid then atom a else .fault .variant
  | .Call _ (.Fn i) _ _ => invoke p a i false
  | .If _ yes no => if a.failed then .fault .leaf else .enter (if a.condition then yes else no)
  | .Switch _ arms => if a.failed then .fault .leaf else
    match arms[a.arm]? with
    | some arm => .enter arm.body
    | none => .fault .badArm
  | .While head cond inv dec body _ => .loop ⟨s.site,head,cond,inv,dec,body⟩
  | .Break d => .jump d true
  | .Continue d => .jump d false
  | .Return _ => if a.failed then .fault .leaf else .ret
  | .Unreachable => .fault .unreachable
  | .Spawn .. => if a.failed then .fault .leaf else if a.switches then .switch else .next
  | .WithLock _ _ i _ => invoke p a i true

def locking (s : Stmt) := match s.kind with | .WithLock .. => true | _ => false

variable {C D : Type}

/-- An exit counts loop delimiters, ignoring arbitrary blocks. A jump out of
    the head of a different loop is allowed. -/
def unwind (leave : Bool) : Nat → Spine C → Except Trap (Spine C)
  | _, [] => .error .badJump
  | d, .block _ :: k => unwind leave d k
  | d+1, .loop .. :: k => unwind leave d k
  | 0, .loop _ .head _ :: _ => .error .badHead
  | 0, .loop l _ _ :: k => .ok (if leave then k else .loop l .top false :: k)

def level : Cont C → Nat
  | .block _ => 0
  | .loop .. => 1

theorem target {leave : Bool} {d : Nat} {k out : Spine C}
    (ok : unwind leave d k = .ok out) :
    ∃ before l phase first after, k = before ++ .loop l phase first :: after ∧
      (before.map level).sum = d ∧ phase ≠ .head ∧
      out = if leave then after else .loop l .top false :: after := by
  induction k generalizing d with
  | nil => simp [unwind] at ok
  | cons x k ih =>
    cases x with
    | block b =>
      obtain ⟨pre,l,q,f,post,rfl,count,rest⟩ := ih (d := d) (by simpa [unwind] using ok)
      exact ⟨.block b :: pre,l,q,f,post,rfl,by simp [level,count],rest⟩
    | loop l q f =>
      cases d with
      | succ d =>
        obtain ⟨pre,m,r,b,post,rfl,count,rest⟩ := ih (d := d) (by simpa [unwind] using ok)
        exact ⟨.loop l q f :: pre,m,r,b,post,rfl,by simp [level,count,Nat.add_comm],rest⟩
      | zero =>
        cases q <;> simp [unwind] at ok
        · exact ⟨[],l,.top,f,k,rfl,rfl,by decide,ok.symm⟩
        · exact ⟨[],l,.body,f,k,rfl,rfl,by decide,ok.symm⟩

theorem missing (leave : Bool) (d : Nat) (k : Spine C) (tooFar : (k.map level).sum ≤ d) :
    unwind leave d k = .error .badJump := by
  induction k generalizing d with
  | nil => rfl
  | cons x k ih =>
    cases x with
    | block b => exact ih d (by simpa [level] using tooFar)
    | loop l p f =>
      simp [level] at tooFar
      cases d with
      | zero => omega
      | succ d => exact ih d (by omega)

#print axioms target
#print axioms missing
end Makoto.S1.Raw
