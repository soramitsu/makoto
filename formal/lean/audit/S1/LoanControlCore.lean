import LoanControlTotal
import LoanCounterValid

/-! Structured Core reader. No fixed bound on nesting or loop count.
The reader's fuel only limits traversal of finite syntax. Head code and
straight-line blocks share one writeback order per block. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
open Control
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

abbrev Code := Tree (List Loop.Op)
abbrev Choice := {o : Sequence.Orders // Sequence.Allowed o}

def model (p : Schema.Program) : Model Frame (List Loop.Op) Choice Value where
  run c ops s := Loop.block p c.val ops s
  test j s := do
    let some (.scalar (.flag b)) := s j | none
    return b
  result j s := s j

def prepend (a : Loop.Op) : Code → Code
  | .seq (.run ops) rest => .seq (.run (a::ops)) rest
  | rest => .seq (.run [a]) rest

def read : Nat → Nat → List Schema.Stmt → Option Code
  | _,_,[] => some .skip
  | 0,_,_::_ => none
  | f+1,d,st::sts => do
    let rest ← read f d sts
    match st.kind with
    | .If (.Copy j) a b => return .seq (.branch j (← read f d a) (← read f d b)) rest
    | .While hd (.Copy j) _ _ body _ =>
      return .seq (.loop (← hd.mapM Loop.read) j (← read f (d+1) body)) rest
    | .Return (some (.Copy j)) => return .seq (.stop (some j)) rest
    | .Return none => return .seq (.stop none) rest
    | .Break i =>
      guard (i < d)
      return .seq (.jump true i) rest
    | .Continue i =>
      guard (i < d)
      return .seq (.jump false i) rest
    | _ => return prepend (← Loop.read st) rest

def decode (p : Schema.Program) (id fuel : Nat) : Option Code := do
  read fuel 0 (← (← p.fns[id]?).body)

def count : Code :=
  .seq (.run Loop.code.setup)
    (.seq (.loop Loop.code.head 4 (.seq (.run Loop.code.body) .skip))
      (.seq (.run Loop.code.tail) (.seq (.stop (some 3)) .skip)))

theorem actual : decode merged 9 7 = some count := by core_refl

def returns (q : Option Value → Frame → Prop) : Control.Post Frame Value
  | .ret v => q v
  | _ => fun _ => False

def run (p : Schema.Program) (id syntaxFuel : Nat) (o : Nat → Choice)
    (s : Frame) (fuel : Nat) : Option (Done Frame Value) := do
  let body ← decode p id syntaxFuel
  Control.eval (model p) o fuel body s 0

/-- A local obligation for any decoded body suffices for successful return,
with every legal schedule. Jumps out of the function cannot satisfy it. -/
theorem total {p : Schema.Program} {id limit : Nat} {code : Code} {s : Frame}
    {q : Option Value → Frame → Prop}
    (decoded : decode p id limit = some code)
    (valid : pre (model p) code (returns q) s) (o : Nat → Choice) :
    ∃ v t i, q v t ∧ ∃ n, ∀ f, n ≤ f → run p id limit o s f = some ⟨.ret v,t,i⟩ := by
  obtain ⟨⟨label,t,i⟩,post,n,exec⟩ := Control.sound (o := o) (i := 0) valid
  cases label with
  | normal | jump _ _ => exact False.elim post
  | ret v =>
    exact ⟨v,t,i,post,n,fun f le => by simp [run,decoded,exec f le]⟩

#print axioms actual
#print axioms total
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
