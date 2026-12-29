import DataCallGuardVerify
import DataCallContextExchange
import DataCallGeneric
import DataCertSteps

/-! Two runtime slice indices. Both are checked before their comparison.
    Duplicate variants reuse one site number in both arms. The unguarded
    call must fail independently, whether it comes first or second.
    Compare the generated rows even when a stale index or a move
    also fails static admission. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536

namespace Swap
open Exchange (byte span wordTy dst swap)
inductive Variant where
  | correct | reversed | duplicate | equal | interrupted
  | negated | negatedDuplicate | negatedInterrupted
  | chain | negatedChain | mixed | repeated | revoked | casted
  | changedLeft | changedRight | moved | movedRight
  deriving DecidableEq

def loans : List Arg := [.Mut ⟨0,[.Index 3]⟩,.Mut ⟨0,[.Index 4]⟩]
def call : Stmt := ⟨.Call none (.Fn 0) loans [],4,span⟩
def intervening : Stmt := ⟨.Let 6 (.Use (.Copy 5)),5,span⟩

def copyBack : Stmt := ⟨.Let 5 (.Use (.Copy 6)),8,span⟩
def delayed (middle : StmtKind) : Block :=
  [intervening,⟨middle,7,span⟩,copyBack,call]

def body (mode : Variant) : Block :=
  let (op,yes,no) : BinOp × Block × Block := match mode with
    | .correct => (.Ne,[call],[])
    | .reversed => (.Ne,[],[call])
    | .duplicate => (.Ne,[call],[call])
    | .equal => (.Eq,[call],[])
    | .interrupted => (.Ne,[intervening,call],[])
    | .negated => (.Eq,[],[call])
    | .negatedDuplicate => (.Eq,[call],[call])
    | .negatedInterrupted => (.Eq,[],[intervening,call])
    | .chain => (.Ne,delayed (.Let 6 (.Use (.Copy 5))),[])
    | .negatedChain => (.Eq,[],delayed (.Let 6 (.Use (.Const (.Bool false)))))
    | .repeated => (.Ne,[intervening,call,call],[])
    | .revoked => (.Ne,[call,⟨.Let 2 (.Cast (.Copy 3) .Usize false),7,span⟩,call],[])
    | .mixed => (.Ne,[intervening,⟨.Let 6 (.Unary .Not (.Copy 5)),7,span⟩,
        ⟨.Let 6 (.Load ⟨5,[]⟩),8,span⟩,⟨.Let 1 (.Len dst),9,span⟩,
        ⟨.Let 5 (.Binary .Ne (.Copy 3) (.Copy 4)),10,span⟩,call],[])
    | .casted => (.Ne,delayed (.Let 2 (.Cast (.Copy 3) .Usize false)),[])
    | .changedLeft => (.Ne,delayed (.Let 3 (.Use (.Copy 4))),[])
    | .changedRight => (.Eq,[],delayed (.Let 4 (.Use (.Copy 3))))
    | .moved => (.Eq,[],delayed (.Let 1 (.Use (.Move 3))))
    | .movedRight => (.Ne,delayed (.Let 6 (.Binary .Ne (.Copy 3) (.Move 4))),[])
  [⟨.BoundsCheck 3 (.Copy 1) dst,0,span⟩,
   ⟨.BoundsCheck 4 (.Copy 2) dst,1,span⟩,
   ⟨.Let 5 (.Binary op (.Copy 3) (.Copy 4)),2,span⟩,
   ⟨.If (.Copy 5) yes no,3,span⟩,
   ⟨.Return none,6,span⟩]

def caller (mode : Variant) : Func :=
  ⟨⟨"sample","swap_if_distinct"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],.Unit,
    [⟨.Source "xs" 0,.Slice byte,false,false,span⟩,⟨.Source "i" 0,wordTy,false,false,span⟩,
     ⟨.Source "j" 0,wordTy,false,false,span⟩,⟨.Temp 0,wordTy,false,false,span⟩,
     ⟨.Temp 1,wordTy,false,false,span⟩,⟨.Temp 2,.Bool,false,false,span⟩,
     ⟨.Temp 3,.Bool,false,false,span⟩],[],[],none,[],[],some (body mode),none,false,span⟩

def program (mode : Variant) : Program :=
  ⟨"sample",["main.mkt"],[],[],[],[],[swap,caller mode],[],none⟩

def wire (mode : Variant) : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode (program mode)) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem accepted (mode : Variant) :
    accepts Mixed.rule (program mode) = (match mode with
      | .changedLeft | .changedRight | .moved | .movedRight => false
      | _ => true) := by
  cases mode <;> evaluate

def decisions (mode : Variant) (depth : Nat) : Option (List Bool) := do
  let goals ← Guard.goals (program mode) depth
  return goals.map fun pair => proves pair.2

theorem rows (mode : Variant) :
    decisions mode 8 = some (match mode with
      | .correct | .negated | .interrupted | .negatedInterrupted | .chain | .negatedChain | .mixed => [true]
      | .repeated => [true,true]
      | .duplicate | .revoked => [true,false]
      | .negatedDuplicate => [false,true]
      | _ => [false]) := by
  cases mode <;> evaluate

theorem short : goals (program .correct) 3 = none := by evaluate

theorem controls (mode : Variant) :
    verify (program mode) 8 = (match mode with
      | .correct | .negated | .interrupted | .negatedInterrupted | .chain | .negatedChain | .mixed | .repeated => true
      | _ => false) := by
  cases mode <;> evaluate

theorem passed : checkedCore (wire .correct) 8 = some (program .correct) := by evaluate

theorem negated : checkedCore (wire .negated) 8 = some (program .negated) := by evaluate

open Generic (array octet)

variable {xs : List UInt8} {i j : Nat}

theorem admissible (len : xs.length < 2^64) (left : i < 2^64) (right : j < 2^64) :
    Static.Admissible (program .correct) (caller .correct) (Generic.values xs i j) := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|_|_|k) v d a b
    · cases a; cases b; simp [array,byte,fits,len,List.all_eq_true,octet,number,Generic.byteOk]
    · cases a; cases b; simpa [caller,Generic.size,wordTy,number,fits] using Generic.inputSize left
    · cases a; cases b; simpa [caller,Generic.size,wordTy,number,fits] using Generic.inputSize right
    · simp [Generic.values] at a
  · simp [Generic.values,Generic.liveSlice,Generic.size,number,Value.live,Value.every,filled]
  · simp [Generic.values,Generic.noOwners,Generic.size,number,Value.owners,Kind.owns]

/-- No assumption of in-bounds or unequal indices. -/
theorem run {n : Nat} {b : Budget}
    (len : xs.length < 2^64) (left : i < 2^64) (right : j < 2^64) :
    (∀ q, Represents (wire .correct) q ↔ q = program .correct) ∧
    ((∃ out, entryAt ((wire .correct).length+1) (wire .correct) 1 (Generic.values xs i j) b n = .success out ∧
      Ensures (program .correct) 1 (Generic.values xs i j) b n out ∧ Lengths (program .correct) (caller .correct)
        (Generic.values xs i j) out) ∨
    ∃ why k ticks, entryAt ((wire .correct).length+1) (wire .correct) 1 (Generic.values xs i j) b n =
      .rejected why k ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  exact verifiedBytes (f := caller .correct) (code := body .correct) passed rfl rfl
    (admissible len left right)

#print axioms accepted
#print axioms rows
#print axioms short
#print axioms admissible
#print axioms run
#print axioms controls
#print axioms passed
#print axioms negated
end Swap
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
