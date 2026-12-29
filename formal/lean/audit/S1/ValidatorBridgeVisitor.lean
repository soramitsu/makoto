import ValidatorBridgeOrder
import ValidatorBridgeStackPackage

/-! Function-graph extraction in the order of walk_stmts. A frame
    represents a suspended statement or switch-arm iterator. Each
    statement calls the visitor before its children are entered.
    Completing the current iterator resumes the one underneath. -/
namespace Makoto.S1.ValidatorBridge.Visitor
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3200000

inductive Task (α β : Type) where
  | block (statements : List α)
  | arms (items : List β)

structure Walker (α β : Type) where
  call : α → Option Nat
  children : α → List (Task α β)
  nested : β → List α

structure State (α β : Type) where
  seen : List Nat
  work : List (Task α β)

variable {α β : Type}

def remember (seen : List Nat) : Option Nat → List Nat
  | none => seen
  | some i => put i seen

def step (v : Walker α β) : State α β → State α β
  | ⟨out,[]⟩ => ⟨out,[]⟩
  | ⟨out,.block []::todo⟩ | ⟨out,.arms []::todo⟩ => ⟨out,todo⟩
  | ⟨out,.block (x::xs)::todo⟩ =>
    ⟨remember out (v.call x),v.children x ++ .block xs :: todo⟩
  | ⟨out,.arms (a::rest)::todo⟩ => ⟨out,.block (v.nested a) :: .arms rest :: todo⟩

def run (v : Walker α β) : Nat → State α β → State α β
  | 0,s => s
  | n+1,s => run v n (step v s)

theorem seq (v : Walker α β) (l r : Nat) (s : State α β) :
    run v (l+r) s = run v r (run v l s) := by
  induction l generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,ih,run]

/-- Each case here corresponds to a call_graphs callback or a
    walk_stmts descent. Ghost steps have a separate visitor. -/
def statements : Walker Stmt SwitchArm where
  call := fun x => match x.kind with
    | .Call _ (.Fn i) _ _ | .Spawn _ i _ | .WithLock _ _ i _ => some i
    | _ => none
  children := fun x => match x.kind with
    | .If _ yes no => [.block yes,.block no]
    | .Switch _ arms => [.arms arms]
    | .While head _ _ _ body _ => [.block head,.block body]
    | _ => []
  nested := SwitchArm.body

/- Iterator advances, including the final test of each empty suffix.
    Counts are determined by the input syntax, independently of targets. -/
mutual
def inside : Stmt → Nat
  | ⟨.If _ a b,_,_⟩ | ⟨.While a _ _ _ b _,_,_⟩ => count a + count b
  | ⟨.Switch _ arms,_,_⟩ => armCount arms
  | _ => 0

def count : List Stmt → Nat
  | [] => 1
  | x::xs => inside x + count xs + 1

def armCount : List SwitchArm → Nat
  | [] => 1
  | ⟨_,body⟩::rest => count body + armCount rest + 1
end

abbrev Jobs := List (Task Stmt SwitchArm)

mutual
theorem visit : ∀ (x : Stmt) (seen : List Nat) (tail : Jobs),
    run statements (inside x) ⟨remember seen (statements.call x),statements.children x ++ tail⟩ =
      ⟨collect seen (targets x),tail⟩
  | ⟨.If _ a b,_,_⟩,seen,tail | ⟨.While a _ _ _ b _,_,_⟩,seen,tail => by
    rw [inside,seq,targets]
    change run statements (count b)
      (run statements (count a) ⟨seen,.block a:: .block b::tail⟩) = _
    rw [block,block]
    simp [collect,List.foldl_append]
  | ⟨.Switch _ as,_,_⟩,seen,tail => by
    simp only [inside,targets]
    exact arms as seen tail
  | ⟨.Call _ (.Fn _) _ _,_,_⟩,_,_ | ⟨.WithLock ..,_,_⟩,_,_ | ⟨.Spawn ..,_,_⟩,_,_
  | ⟨.Let ..,_,_⟩,_,_ | ⟨.BoundsCheck ..,_,_⟩,_,_ | ⟨.Assign ..,_,_⟩,_,_ | ⟨.Return ..,_,_⟩,_,_
  | ⟨.Unreachable,_,_⟩,_,_ | ⟨.Ghost ..,_,_⟩,_,_ | ⟨.Break ..,_,_⟩,_,_ | ⟨.Continue ..,_,_⟩,_,_
  | ⟨.VariantCheck ..,_,_⟩,_,_ | ⟨.RangeCheck ..,_,_⟩,_,_ | ⟨.Drop ..,_,_⟩,_,_ => by
    simp [inside,run,targets,collect,remember,statements]

theorem block : ∀ (xs : List Stmt) (seen : List Nat) (tail : Jobs),
    run statements (count xs) ⟨seen,.block xs::tail⟩ = ⟨collect seen (targetsIn xs),tail⟩
  | [],_,_ => by simp [run,count,step,targetsIn,collect]
  | x::xs,seen,tail => by
    rw [count,run,step,seq,visit,block,targetsIn]
    simp [collect,List.foldl_append]

theorem arms : ∀ (as : List SwitchArm) (seen : List Nat) (tail : Jobs),
    run statements (armCount as) ⟨seen,.arms as::tail⟩ = ⟨collect seen (targetsOf as),tail⟩
  | [],_,_ => by simp [run,armCount,step,targetsOf,collect]
  | ⟨_,body⟩::rest,seen,tail => by
    rw [armCount,run,step,seq]
    change run statements _ (run statements _ ⟨seen,.block body:: .arms rest::tail⟩) = _
    rw [block,arms,targetsOf]
    simp [collect,List.foldl_append]
end

def row (f : Func) : List Nat := match f.body with
  | none => []
  | some code => (run statements (count code) ⟨[],[.block code]⟩).seen.reverse

def table (p : Schema.Program) : Graph := p.fns.map row

theorem exactRow (f : Func) : row f = edges f := by
  unfold row edges
  cases f.body with
  | none => rfl
  | some code =>
    simp only [block]
    exact pop _

theorem exactTable (p : Schema.Program) : table p = graph p := by
  simp [table,graph,funext exactRow]

open Raw Raw.Full Raw.Full.Goal
variable {p : Schema.Program}

/-- The statement visitor and iterative cycle detector impose exactly the
    all-functions order, including launched and lock-held callees. -/
theorem accepted_iff :
    Stack.Run (table p) (Stack.start (table p)) .success ↔ ∃ level, Descends p level := by
  rw [exactTable,Stack.success_iff,← check_iff]
  rfl

theorem package [Meaning] {r : Package.Replay α} {bytes : List UInt8} {fuel : Nat}
    {rows : List (List α)} (read : decodeAt fuel bytes = some p)
    (calls : Calls.accepts handed p = true)
    (order : Stack.Run (table p) (Stack.start (table p)) .success)
    (valid : Package.table r p rows = true) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p :=
  Stack.package read calls (by simpa only [exactTable] using order) valid

#print axioms block
#print axioms exactRow
#print axioms exactTable
#print axioms accepted_iff
#print axioms package
end Makoto.S1.ValidatorBridge.Visitor
