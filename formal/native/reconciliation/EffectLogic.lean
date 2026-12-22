import EffectLemmas

/-! Each projected helper argument is either identical in the two
readers, or carries a proof for the two differing computations.
Slots accept arbitrary values, independently for every argument of
every event. Branch oracles may choose either successor at each test. -/
namespace NiuePay.Effects
set_option autoImplicit false

abbrev Inputs := Nat → Nat

structure Arg where
  pair : Inputs → Nat × Nat
  same : ∀ v, (pair v).1 = (pair v).2

def literal (n : Nat) : Arg := ⟨fun _ => (n,n),fun _ => rfl⟩
def slot : Arg := ⟨fun v => (v 0,v 0),fun _ => rfl⟩

inductive Op where
  | AArch64_SetLSInstructionSyndrome | AddWithCarry | BTypeNext | BigEndian
  | BranchNotTaken | BranchTo | C | CheckFPAdvSIMDEnabled64 | CheckFPEnabled64
  | CheckSPAlignment | ConditionHolds | CreateAccDescASIMD | CreateAccDescGPR
  | ExtendReg | FPCR_read | HaveLSE2Ext | IsMerging | Mem_read | Mem_read__1
  | Mem_set | Mem_set__1 | N | Reduce | SP_read | SP_set | ShiftReg | V
  | V_read | V_set | Vpart_read | X_read | X_set | Z
  deriving DecidableEq, Repr

abbrev Statement := Op × List Arg
abbrev Event := Op × List Nat
abbrev Env := Nat → Nat → Inputs

inductive Tree where
  | leaf (initial : Statement) (tail : List Statement)
  | test (no yes : Tree)

def Tree.choose (decisions : Nat → Bool) (depth : Nat) : Tree → Statement × List Statement
  | .leaf x xs => (x,xs)
  | .test no yes =>
    if decisions depth then yes.choose decisions (depth+1)
    else no.choose decisions (depth+1)

def arguments (c : Bool) (env : Nat → Inputs) (j : Nat) : List Arg → List Nat
  | [] => []
  | a::as =>
    let x := a.pair (env j)
    (if c then x.2 else x.1) :: arguments c env (j+1) as

def event (c : Bool) (env : Env) (i : Nat) (s : Statement) : Event :=
  (s.1,arguments c (env i) 0 s.2)

def events (c : Bool) (env : Env) (i : Nat) : List Statement → List Event
  | [] => []
  | s::ss => event c env i s :: events c env (i+1) ss

def Tree.observe (tree : Tree) (c : Bool) (env : Env) (decisions : Nat → Bool) : List Event :=
  let path := tree.choose decisions 0
  event c env 0 path.1 :: events c env 1 path.2

theorem argumentEq (env : Nat → Inputs) (j : Nat) (args : List Arg) :
    arguments true env j args = arguments false env j args := by
  induction args generalizing j with
  | nil => rfl
  | cons a as ih => simp only [arguments,if_true,Bool.false_eq_true,if_false,a.same,ih]

theorem eventEq (env : Env) (i : Nat) (s : Statement) :
    event true env i s = event false env i s := by
  simp only [event,argumentEq]

theorem traceEq (env : Env) (i : Nat) (ss : List Statement) :
    events true env i ss = events false env i ss := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih => simp only [events,eventEq,ih]

theorem equivalence (tree : Tree) (env : Env) (decisions : Nat → Bool) :
    tree.observe true env decisions = tree.observe false env decisions ∧
    tree.observe false env decisions ≠ [] := by
  simp only [Tree.observe,eventEq,traceEq]
  exact ⟨True.intro,List.cons_ne_nil _ _⟩

#print axioms argumentEq
#print axioms eventEq
#print axioms traceEq
#print axioms equivalence
end NiuePay.Effects
