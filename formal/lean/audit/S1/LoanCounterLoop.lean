import LoanMachineSuspend

/-! Execute the counter directly on the numbered locals of the merged
program. Interpret every live scalar copy and arithmetic operation. Only
the two call forms recognized by the physical loan adapter are admitted.
Its step call already executes the nested dispatch and checked subtraction.
The reader verifies that exact helper body too. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
open Fixture (Row)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

inductive Op
  | copy (dst src : Nat)
  | zero16 (dst : Nat)
  | positive (dst src : Nat)
  | increment (dst src : Nat)
  | step | dispatch

structure Code where
  setup : List Op
  head : List Op
  cond : Nat
  body : List Op
  tail : List Op
  result : Nat

def read (st : Schema.Stmt) : Option Op :=
  match st.kind with
  | .Let dst (.Use (.Copy src)) | .Assign ⟨dst,[]⟩ (.Copy src) => some (.copy dst src)
  | .Let dst (.Use (.Const (.Int "0" .U16))) => some (.zero16 dst)
  | .Let dst (.Binary .Gt (.Copy src) (.Const (.Int "0" .U8))) => some (.positive dst src)
  | .Let dst (.Binary .Add (.Copy src) (.Const (.Int "1" .U16))) => some (.increment dst src)
  | .Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] [] => some .step
  | .Call none (.Fn 8) [.Mut ⟨1,[]⟩] [] => some .dispatch
  | _ => none

def program (p : Schema.Program) : Option Code := do
  let [a,b,⟨.While head (.Copy i) _ _ body _,_,_⟩,d,⟨.Return (some (.Copy r)),_,_⟩] :=
    (← (← p.fns[9]?).body) | none
  let [⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],_,_⟩,
       ⟨.Let 2 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .U8))),_,_⟩,
       ⟨.Return (some (.Copy 2)),_,_⟩] := (← (← p.fns[10]?).body) | none
  return ⟨[← read a,← read b],← head.mapM read,i,← body.mapM read,[← read d],r⟩

def code : Code := ⟨[.copy 2 0,.zero16 3],[.positive 4 2],4,
  [.step,.copy 2 5,.increment 6 3,.copy 3 6],[.dispatch],3⟩

theorem actual_code : program merged = some code := by core_refl

def applyOp (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Op → Option Frame
  | .copy dst src => do
    let some (.scalar x) := s src | none
    return setSlot s dst (some (.scalar x))
  | .zero16 dst => some (setSlot s dst (some (.num .u16 0)))
  | .positive dst src => do
    let some (.scalar (.num .u8 n)) := s src | none
    return setSlot s dst (some (.scalar (.flag (decide (0 < n)))))
  | .increment dst src => do
    let some (.scalar (.num .u16 n)) := s src | none
    guard (0 ≤ n ∧ n < 65535)
    return setSlot s dst (some (.num .u16 (n+1)))
  | .step => suspendedStep p order s
  | .dispatch => suspendedExit p order s

def block (p : Schema.Program) (order : Sequence.Orders) (ops : List Op) (s : Frame) :=
  ops.foldlM (applyOp p order) s

abbrev Schedule := Nat → Sequence.Orders
def Legal (o : Schedule) := ∀ i, Sequence.Allowed (o i)

structure Answer where
  value : Value
  frame : Frame
  iterations : Nat

/-- Each guard evaluation, including the final false one, takes one unit
of fuel. The sequence of writeback orders is indexed by iteration number. -/
def cycle (p : Schema.Program) (c : Code) (o : Schedule) :
    Nat → Nat → Frame → Option Answer
  | 0,_,_ => none
  | fuel+1,i,s => do
    let h ← block p (o i) c.head s
    let some (.scalar (.flag b)) := h c.cond | none
    if b then
      let next ← block p (o i) c.body h
      cycle p c o fuel (i+1) next
    else
      let final ← block p (o i) c.tail h
      let r ← final c.result
      return ⟨r,final,i⟩

def run (p : Schema.Program) (o : Schedule) (fuel : Nat) (n : Nat) (array : Value) :
    Option Answer := do
  let c ← program p
  guard (n < 256)
  let start ← block p (o 0) c.setup (argument n array)
  cycle p c o fuel 0 start

def observe (r : Answer) := (r.value,r.frame 1,r.iterations)

def Live (s : Frame) (n i : Nat) (array : Value) :=
  s 1 = some array ∧ s 2 = some (.num .u8 n) ∧ s 3 = some (.num .u16 i)

def head (s : Frame) (b : Bool) := setSlot s 4 (some (.scalar (.flag b)))

theorem setup (p : Schema.Program) (o : Sequence.Orders) (n : Nat) (a : Value) :
    ∃ s, block p o code.setup (argument n a) = some s ∧ Live s n 0 a :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem test {s : Frame} {n i : Nat} {a : Value} (p : Schema.Program) (o : Sequence.Orders)
    (live : Live s n i a) :
    block p o code.head s = some (head s (decide (0 < n))) := by
  simp [block,code,List.foldlM,applyOp,live.2.1,head,Value.num]

theorem saved {s : Frame} {n i : Nat} {a : Value} (live : Live s n i a) :
    retained s n a = s := by
  funext j
  by_cases h : j = 2
  · subst j; exact live.2.1.symm
  by_cases g : j = 1
  · subst j; exact live.1.symm
  simp only [retained,bindArray,setSlot,h,g,if_false]

theorem keep {s : Frame} {n i : Nat} {a : Value} (h : Live s n i a) (b : Bool) :
    Live (head s b) n i a := h

#print axioms actual_code
#print axioms test
#print axioms saved
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
