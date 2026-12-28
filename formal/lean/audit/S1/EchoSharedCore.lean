import SharedCells
import HeapRecords
import EchoLockCore

/-! Extract the two fallible allocations and the clone and spawn window
    in Echo. The denial arms include their drops and exit status. The
    worker forwards both handles into the service by move. -/
namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def mutex : Schema.Ty := .Mutex (.Refined 2)
def atomic : Schema.Ty := .Atomic (.Int .U64)

def matchesRecord (p : Schema.Program) (id : Nat) (ty : Schema.Ty) (name : String)
    (op : HeapOp) : Bool :=
  match p.fns[id]?, Heap.Contracts.record ty name op with
  | some f,some g =>
    match Windows.CoreBytes.encode 1000 f.json, Windows.CoreBytes.encode 1000 g.json with
    | some a,some b => decide (a = b)
    | _,_ => false
  | _,_ => false

theorem sameRecord {p : Schema.Program} {id : Nat} {ty : Schema.Ty} {name : String}
    {op : HeapOp} (ok : matchesRecord p id ty name op = true) :
    ∃ f g, p.fns[id]? = some f ∧ Heap.Contracts.record ty name op = some g ∧ f.json = g.json := by
  unfold matchesRecord at ok
  split at ok <;> try contradiction
  rename_i f g idx record
  split at ok <;> try contradiction
  rename_i a b actual published
  have eq := of_decide_eq_true ok
  subst b
  exact ⟨f,g,idx,record,Windows.CoreBytes.encode_injective actual published⟩

def localTypes (f : Func) (xs : List (Nat × Schema.Ty)) :=
  xs.all fun (i,t) => (f.locals[i]?).any fun d => !d.ghost && decide (d.ty = t)

def interface (f : Func) :=
  (match f.params,f.ret with | [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩],.Unit => true | _,_ => false) &&
  localTypes f [(0,.Int .I64),(1,.Shared mutex),(2,.Shared atomic),(3,.Int .U64)] &&
  f.intrinsic.isNone && f.effects.contains .Thread

def closure (f : Func) : Bool :=
  interface f && match f.body with
  | some [⟨.Call none (.Fn 7) [.Value (.Copy 0),.Value (.Move 1),.Value (.Move 2),
      .Value (.Copy 3)] [],0,_⟩,⟨.Return none,1,_⟩] => true
  | _ => false

def entryTypes (f : Func) :=
  f.intrinsic.isNone && f.effects.contains .Alloc && f.effects.contains .Thread &&
    f.params.isEmpty && decide (f.ret = .Int .U8) &&
    localTypes f [(7,.Refined 2),(8,mutex),(9,.Option (.Shared mutex)),(10,.Shared mutex),
      (11,.Shared mutex),(12,.Shared mutex),(13,atomic),(14,.Option (.Shared atomic)),
      (15,.Shared atomic),(16,.Shared atomic),(17,.Shared atomic),(21,.Int .U64),
      (27,.Int .I64),(31,.Shared mutex),(32,.Shared mutex),(33,.Shared atomic),
      (34,.Shared atomic),(35,.Option (.Task .Unit))]

def maker (op : SyncOp) (input output : Schema.Ty) (f : Func) : Bool :=
  (match f.intrinsic with | some (.Sync k) => decide (k = op) | _ => false) &&
  f.body.isNone && (match f.params with | [⟨0,.Value⟩] => decide (f.ret = output) | _ => false) &&
    localTypes f [(0,input)]

def declarations (p : Schema.Program) :=
  (p.fns[23]?).any (maker .AtomicNew (.Int .U64) atomic) &&
  (p.fns[24]?).any (maker .MutexNew (.Refined 2) mutex) &&
  matchesRecord p 31 atomic "Atomic<u64>" .SharedClone &&
  matchesRecord p 32 mutex "Mutex<echo::Stats>" .SharedClone &&
  matchesRecord p 33 atomic "Atomic<u64>" .SharedTryNew &&
  matchesRecord p 34 mutex "Mutex<echo::Stats>" .SharedTryNew

inductive Op where
  | take (site dst callee src : Nat)
  | zero (site dst callee : Nat)
  | unwrap (site src bind dst moved denied : Nat) (drop : Option (Nat × Nat)) (status : String)
  | move (site dst src : Nat)
  | copy (site dst callee src : Nat)
  | spawn (site dst callee socket m a n : Nat)
  deriving DecidableEq

def denial : List Stmt → Option (Nat × Option (Nat × Nat) × String)
  | [⟨.Return (some (.Const (.Int z .U8))),r,_⟩] => some (r,none,z)
  | [⟨.Drop ⟨i,[]⟩,d,_⟩,⟨.Return (some (.Const (.Int z .U8))),r,_⟩] => some (r,some (d,i),z)
  | _ => none

def instruction : Stmt → Option Op
  | ⟨.Call (some d) (.Fn i) [.Value (.Move j)] [],z,_⟩ => some (.take z d i j)
  | ⟨.Call (some d) (.Fn i) [.Value (.Const (.Int "0" .U64))] [],z,_⟩ => some (.zero z d i)
  | ⟨.Switch (.Move j) [⟨.Bind 1 [some x],[⟨.Let d (.Use (.Move y)),t,_⟩]⟩,⟨.None,no⟩],z,_⟩ => do
    guard (x = y)
    let (r,drop,status) ← denial no
    return .unwrap z j x d t r drop status
  | ⟨.Let d (.Use (.Move j)),z,_⟩ => some (.move z d j)
  | ⟨.Call (some d) (.Fn i) [.Shared ⟨j,[]⟩] [],z,_⟩ => some (.copy z d i j)
  | ⟨.Spawn d i [.Copy socket,.Move m,.Move a,.Copy n],z,_⟩ => some (.spawn z d i socket m a n)
  | _ => none

def extract (p : Schema.Program) : Option (List Op × List Op) := do
  guard (p.entry = some 10)
  let f ← p.fns[10]?
  guard (entryTypes f)
  let code ← f.body
  let loop ← code[21]?
  let .While _ _ _ _ body _ := loop.kind | none
  let setup ← ((code.drop 9).take 8).mapM instruction
  let launch ← ((body.drop 10).take 5).mapM instruction
  return (setup,launch)

def setup : List Op :=
  [.take 12 8 24 7,.take 13 9 34 8,.unwrap 14 9 11 10 15 16 none "2",.move 17 12 10,
   .zero 18 13 23,.take 19 14 33 13,.unwrap 20 14 16 15 21 23 (some (22,12)) "2",.move 24 17 15]

def launch : List Op :=
  [.copy 50 31 32 12,.move 51 32 31,.copy 52 33 31 17,.move 53 34 33,.spawn 54 35 14 27 32 34 21]

def check (p : Schema.Program) :=
  EchoLock.program p && (p.fns[7]?).any interface && (p.fns[14]?).any closure &&
    declarations p && decide (extract p = some (setup,launch))

def verify (bs : List UInt8) := (EchoLock.decode bs).any check

#print axioms sameRecord
end Makoto.S1.EchoShared
