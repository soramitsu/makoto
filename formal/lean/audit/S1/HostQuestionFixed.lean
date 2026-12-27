import DataGoalGen
import HostQuestionFacts

/-! Fixed-size host replies. The private Core projection carries the
    argument tuple. It is never used as the operation's return value.
    Reserve separate interpretation slots beyond the program's table. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Fixed
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def operations : List HostOp :=
  [.X25519Public,.X25519Shared,.MlKem768Public,.MlKem768Decap,.Argon2id,.BlsSign]

def slot (p : Schema.Program) (op : HostOp) := p.specFns.length + operations.idxOf op

def symbol (p : Schema.Program) (i : Nat) : Option String := do
  guard (p.specFns.length ≤ i)
  let op ← operations[i - p.specFns.length]?
  return "Makoto.V2.Host." ++ HostSignatures.name op

theorem outside (p : Schema.Program) (op : HostOp) :
    p.specFns[slot p op]? = none :=
  List.getElem?_eq_none (Nat.le_add_right _ _)

theorem named (p : Schema.Program) (op : HostOp) (included : op ∈ operations) :
    symbol p (slot p op) = some ("Makoto.V2.Host." ++ HostSignatures.name op) := by
  simp only [symbol,slot,guard, Nat.le_add_right,if_true,Option.bind_eq_bind,
    Nat.add_sub_cancel_left]
  have positions : ∀ o ∈ operations, operations[operations.idxOf o]? = some o := by
    intro o h
    simp only [operations,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> subst o <;> rfl
  rw [positions _ included]
  rfl

/-- Derive the exact input tuple, including the used prefix and the
    count itself. The final buffer is never an observation argument. -/
def tuple : HostOp → List Term → Option (List Term)
  | .X25519Public,[key,_] | .MlKem768Public,[key,_] => some [key]
  | .X25519Shared,[key,input,_] | .MlKem768Decap,[key,input,_] => some [key,input]
  | .Argon2id,[password,n,salt,m,t,d,_] =>
    some [.part password (.int 0) n,n,salt,m,t,d]
  | .BlsSign,[key,msg,n,domain,aug,_] =>
    some [key,.part msg (.int 0) n,n,domain,aug]
  | _,_ => none

def seqBytes : Schema.Ty := .Seq (.Int .U8)

def projection (op : HostOp) (g : SpecFn) : Bool :=
  let tys := (HostSignatures.params op).dropLast.map fun (_,ty) =>
    if ty = byteSlice then seqBytes else ty
  g.name.modName == "__makoto_intrinsics" &&
    g.name.name == ((HostSignatures.name op).drop 3).toString ++ "_input" &&
    !g.isPublic && !g.recursive && !g.isSealed && g.requires.isEmpty && g.decreases.isEmpty &&
    g.locals.all (fun d => !d.ghost && !d.isMutable) &&
    decide (g.ret = seqBytes ∧ g.params = List.range tys.length ∧ g.locals.map (·.ty) = tys) &&
    match g.body with
    | ⟨.Local 0,ty,_⟩ => decide (ty = seqBytes)
    | _ => false

def status (result : Term) (n : Nat) : Term :=
  .bin .or (((Term.int (-4095)).le result).and (result.le (.int (-1)))) (result.eq (.int n))

def written (p : Schema.Program) (op : HostOp) (result w : Term) (args : List Term) : Term :=
  .imp (.le (.int 0) result) (.eq w (.app (slot p op) (chain args)))

def terms (p : Schema.Program) (op : HostOp) (n : Nat)
    (old current result w : Term) (args : List Term) : List Term :=
  status result n :: (windowTerms old current result (.int 0) (.int n) w ++ [written p op result w args])

def expand (p : Schema.Program) (op : HostOp) (site first : Nat) (ts : List Term)
    (after : List (Option Term)) (result : Term) (targets : Calls.Targets) (clauses : List Term) :
    Option (List Var × List Term) := do
  let (.fixed n,.fixed k) := HostDispatch.response op | none
  guard (n = k ∧ op ∈ operations)
  let [(i,some ⟨_,[]⟩)] := targets | none
  let args ← tuple op ts
  guard (i = args.length)
  let old ← ts[i]?
  let some current ← after[i]? | none
  let [range,frame,.bin .imp test (.bin .eq window (.app j actual))] := clauses | none
  let g ← p.specFns[j]?
  guard (projection op g)
  guard (range = status result n ∧ frame = originalFrame old current result (.int 0) (.int n))
  guard (test = .bin .ge result (.int 0) ∧ window = .part current (.int 0) (.int n) ∧ actual = chain args)
  let w : Var := ⟨first,byteSlice,.window site⟩
  return ([w],terms p op n old current result (.var w.name) args)

#print axioms outside
#print axioms named
end Makoto.S1.Raw.Full.HostQuestions.Fixed
