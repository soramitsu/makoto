import ValidatorBridgeJoinBranch

/-! Two optional branch exits and a common return. The condition reads
    the actual argument, so the same body can execute either branch. -/
namespace Makoto.S1.ValidatorBridge.Flow.Entry.Cases
open Schema Raw Raw.Full
set_option autoImplicit false

def stmt (site : Nat) (kind : StmtKind) : Stmt := ⟨kind,site,⟨0,0,0⟩⟩

def arm (site : Nat) (value : Bool) : Nat → Block
  | 0 => []
  | 1 => [stmt site (.Let 1 (.Use (.Const (.Bool value))))]
  | 2 => [stmt site (.Return (some (.Copy 0)))]
  | _ => [stmt site .Unreachable]

def rest (site : Nat) : Nat → Block
  | 0 => []
  | 1 => [stmt site (.Return (some (.Copy 1)))]
  | _ => [stmt site (.Return (some (.Copy 0)))]

def fn (i j k : Nat) : Func :=
  let x : LocalDecl := ⟨.Source "flag" 0,.Bool,false,false,⟨0,0,0⟩⟩
  let y : LocalDecl := ⟨.Temp 0,.Bool,false,false,⟨0,0,0⟩⟩
  let yes := arm 1 true i
  let no := arm (1 + yes.length) false j
  let code := stmt 0 (.If (.Copy 0) yes no) :: rest (1 + yes.length + no.length) k
  ⟨⟨"main","choose"⟩,true,false,false,false,[],[⟨0,.Value⟩],.Bool,[x,y],
   [],[],none,[],[],some code,none,false,⟨0,0,0⟩⟩

private def output (name : String) (op : Intrinsic) (ty : Option Ty) : Func :=
  let span : Span := ⟨4294967295,0,0⟩
  let locals : List LocalDecl := ty.toList.map fun t => ⟨.Source "x" 0,t,false,false,span⟩
  let params : List Param := ty.toList.map fun _ => ⟨0,.Value⟩
  ⟨⟨"@builtin",name⟩,true,false,false,false,[],params,.Unit,locals,[],[],none,[],
    [.Io],none,some op,false,span⟩

/-- The five fixed output declarations precede every user function. -/
def pkg (f : Func) : Schema.Program :=
  ⟨"join",["main.mkt"],[],[],[],[],[
    output "print_int" .PrintInt (some (.Int .I64)),
    output "print_uint" .PrintUint (some (.Int .U64)),
    output "print_bool" .PrintBool (some .Bool),
    output "print_str" .PrintStr none,output "println" .Println none,f],[],none⟩

def check (i j k : Nat) : Bool := Entry.accepts (pkg (fn i j k)) (fn i j k)

theorem assigned : check 1 1 1 = true ∧ check 0 1 1 = false ∧ check 1 0 1 = false := by cbv

theorem returns : check 2 1 1 = true ∧ check 1 2 1 = true ∧ check 2 3 0 = true := by cbv

theorem refused : check 2 3 1 = false ∧ check 1 1 0 = false := by cbv

theorem safe (x : Bool) (b : Budget) (n : Nat) :
    (∃ out, enter (pkg (fn 1 1 1)) 5 [bit x] b n = .success out) ∨
    ∃ why i ticks, enter (pkg (fn 1 1 1)) 5 [bit x] b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  have ready : init (pkg (fn 1 1 1)) (fn 1 1 1) [bit x] = some ⟨[bit x,empty],[],[]⟩ := by
    cases x <;> cbv
  exact Entry.outcome assigned.1 rfl ready

#print axioms assigned
#print axioms returns
#print axioms refused
#print axioms safe
end Makoto.S1.ValidatorBridge.Flow.Entry.Cases
