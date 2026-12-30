import HostProjectedGoalQuestions

/-! Normalize result, old and unmodified parameter reads to
    the same logical input. Retain the element type on each subscript
    because it controls the default outside the sequence. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

inductive Term where
  | input (index : Nat)
  | bound (index : Nat)
  | number (value : Int)
  | length (xs : Term)
  | field (x : Term) (index : Nat)
  | subscript (ty : Schema.Ty) (xs i : Term)
  deriving DecidableEq

def normalize (f : Func) (j : Nat) : Nat → Bool → Spec → Option Term
  | 0,_,_ => none
  | _+1,past,⟨.Local l,_,_⟩ =>
    if past || !Goal.exclusive f l then some (.input l) else none
  | _+1,_,⟨.Bound l,_,_⟩ => some (.bound l)
  | _+1,_,⟨.Int s,_,_⟩ => s.toInt?.map Term.number
  | _+1,_,⟨.Result,_,_⟩ => some (.input j)
  | n+1,_,⟨.Old x,_,_⟩ => normalize f j n true x
  | n+1,past,⟨.View x,_,_⟩ | n+1,past,⟨.Lift x,_,_⟩ => normalize f j n past x
  | n+1,past,⟨.SeqLen xs,_,_⟩ => (normalize f j n past xs).map Term.length
  | n+1,past,⟨.Field x i,_,_⟩ => (normalize f j n past x).map (Term.field · i)
  | n+1,past,⟨.SeqIndex xs i,ty,_⟩ => do
    return .subscript ty (← normalize f j n past xs) (← normalize f j n past i)
  | _,_,_ => none

def denote (p : Schema.Program) (v : Goal.View) : Term → Goal.Image
  | .input l => v.old l
  | .bound l => v.bound l
  | .number x => .int x
  | .length xs => .int (denote p v xs).children.length
  | .field x i => ((denote p v x).children[i]?).getD .unit
  | .subscript ty xs i =>
    Goal.nth (Goal.default p ty) (denote p v xs).children (denote p v i).num

def view (v : Goal.View) (past : Bool) : Goal.View :=
  {v with cur := if past then v.old else v.cur}

theorem agrees [Goal.Meaning] {b : Spec} {past : Bool} {t : Term} {v : Goal.View}
    (rel : Related f j v) (ok : normalize f j n past b = some t) :
    Goal.mean p (view v past) b = denote p v t := by
  induction n generalizing b past t with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨kind,ty,sp⟩ := b
    cases kind <;> simp only [normalize] at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i keep
      cases ok
      cases past
      · simp at keep
        simpa [Goal.mean,view,denote] using rel.2 _ keep
      simp [Goal.mean,view,denote]
    · cases ok; simp [Goal.mean,view,denote]
    · cases ok; simp [Goal.mean,view,denote,rel.1]
    · simp only [Goal.mean]; exact ih ok
    · obtain ⟨x,read,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [Goal.mean,read,denote]
    · simp only [Goal.mean]; exact ih ok
    · obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [Goal.mean,ih hit,denote]
    · simp only [Goal.mean]; exact ih ok
    · obtain ⟨xs,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [Goal.mean,ih hit,denote]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨xs,base,k,index,rfl⟩ := ok
      simp only [Goal.mean,ih base,ih index,denote]

#print axioms agrees
end Makoto.S1.HostReserve.Projected.Post
