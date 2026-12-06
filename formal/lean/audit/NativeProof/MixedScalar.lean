import audit.NativeProof.DirectLet
import audit.NativeProof.MixedLogic
import audit.NativeProof.MixedInteger
import audit.NativeProof.MixedCompare

namespace NativeProof.MixedScalar
open BinderRead BinderTrace ScalarConstruction MixedLogic MixedGraph DirectFormula

inductive Input : SortTag → Type where
  | global (tag : SortTag) (id : Nat) : Input tag
  | comparison (op : MixedCompare.Op) (a b : MixedInteger.Expr) : Input .prop

abbrev Term := MixedLogic.Expr Input

/-- A numeric operand cannot use or introduce an ID that is an active
logical local. Check this on the integer syntax prior to its successful
visit. Rust checks the same carrier and binder collisions during traversal. -/
def avoids (taken : Nat → Bool) : MixedInteger.Expr → Bool
  | .lit _ => true
  | .var id => !taken id
  | .neg a => avoids taken a
  | .bin _ a b => avoids taken a && avoids taken b
  | .bind id a b => !taken id && avoids taken a && avoids taken b

def binderKind : SortTag → BinderRead.Kind | .bool => .bool | .prop => .prop

def gate : SortTag → Val → Option Nat | .bool,.bool i | .prop,.prop i => some i | _,_ => none

def logicalValue : SortTag → Source α → Option Bool
  | .bool,.boolean b | .prop,.proposition b => some b
  | _,_ => none

def globalValue (bound : MixedInteger.Decls) (rho : Nat → Source α) (t : SortTag) (id : Nat) :=
  (bound id).bind fun (pos,_) => logicalValue t (rho pos)

def read (bound : MixedInteger.Decls) (cap : Nat) :
    (t : SortTag) → Input t → (Nat → Bool) → State → Option (State × Nat)
  | t, .global _ id, taken, s => do
    if taken id then none else
      let (out,v) ← BinderRead.read (fun _ => none) bound cap id s
      return (out,← gate t v)
  | _, .comparison op a b, taken, s => do
    if !(avoids taken a && avoids taken b) then (none : Option Unit)
    let (left,r) ← MixedInteger.compile bound cap (fun _ => none) s a
    let (right,q) ← MixedInteger.compile bound cap (fun _ => none) left b
    let (out,i) ← MixedCompare.compareRows op right.arena r q
    return ({right with arena := out},i)

def numbers (bound : MixedInteger.Decls) (rho : Nat → Source α) (id : Nat) : Option Int := do
  let (p,_) ← bound id
  match rho p with | .num z => some z | _ => none

private instance (op : MixedCompare.Op) (x y : Int) : Decidable (MixedCompare.relation op x y) := by
  cases op <;> unfold MixedCompare.relation <;> infer_instance

def evaluateInput (bound : MixedInteger.Decls) (rho : Nat → Source α) :
    (t : SortTag) → Input t → (Nat → Bool) → Option Bool
  | t, .global _ id, _ => globalValue bound rho t id
  | _, .comparison op a b, _ => do
    let left ← MixedInteger.evaluate (numbers bound rho) a
    let right ← MixedInteger.evaluate (numbers bound rho) b
    return decide (MixedCompare.relation op left right)

def run (bound : MixedInteger.Decls) (cap : Nat) (t : Term tag) (s : State) :=
  visit (read bound cap) (fun i => (bound i).isSome) (fun _ => none) t s

def source (bound : MixedInteger.Decls) (rho : Nat → Source α) (t : Term tag) :=
  MixedLogic.evaluate (evaluateInput bound rho) (fun i => (bound i).isSome) (fun _ => none) t

theorem from_growth {s out : State} (h : MixedInteger.Growth s out) : Advance s out :=
  ⟨h.usedPrefix,fun i n found => by rw [h.arena]; exact found⟩

private theorem represented_gate (t : SortTag) (v : Val) (x : Source α) (gateEq : gate t v = some i)
    (rep : Represents xs m v x) : logicalValue t x = some (m i) := by
  cases t <;> cases v <;> cases x <;> simp_all [gate,logicalValue,Represents]

theorem comparison (bound : MixedInteger.Decls) (cap : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (t : SortTag) (x : Input t) (taken : Nat → Bool)
    (s out : State) (i : Nat) (inv : Invariant n cap rho s) (ok : read bound cap t x taken s = some (out,i)) :
    MixedLogic.Result n cap rho s out i (evaluateInput bound rho t x taken) := by
  cases x with
  | global t id =>
    by_cases localId : taken id
    · simp [read,localId] at ok
    cases fetch : BinderRead.read (fun _ => none) bound cap id s with
    | none => simp [read,localId,fetch] at ok
    | some pair =>
      obtain ⟨next,v⟩ := pair
      cases tag : gate t v with
      | none => simp [read,localId,fetch,tag] at ok
      | some j =>
        obtain ⟨rfl,rfl⟩ : next = out ∧ j = i := by simpa [read,localId,fetch,tag] using ok
        have valid := (after_read _ _ _ _ _ inv _ _ decl fetch).1
        have advance := DirectLet.read_advance _ _ _ _ _ inv.arena fetch
        have val : ValueAt next rho j (globalValue bound rho t id) := by
          cases found : bound id with
          | none => rw [BinderRead.missing_refused _ _ _ _ _ rfl found] at fetch; contradiction
          | some pair =>
            obtain ⟨p,k⟩ := pair
            intro tail m truth
            simpa [globalValue,found] using represented_gate t v (rho p) tag
              (nonlocal_value _ _ _ _ rho inv _ bound decl rfl found fetch tail m truth)
        exact ⟨valid,⟨advance.appended,advance.retained⟩,valueAt_bound _ _ _ _ valid.arena val,val⟩
  | comparison op a b =>
    by_cases allowed : avoids taken a && avoids taken b
    · cases left : MixedInteger.compile bound cap (fun _ => none) s a with
      | none => simp [read,allowed,left] at ok
      | some pair =>
        obtain ⟨l,r⟩ := pair
        have lhs := MixedInteger.compile_sound a n cap rho bound decl s l (fun _ => none) (numbers bound rho)
          inv (MixedInteger.empty_scope ..) left
        cases right : MixedInteger.compile bound cap (fun _ => none) l b with
        | none => simp [read,allowed,left,right] at ok
        | some pair =>
          obtain ⟨v,q⟩ := pair
          have rhs := MixedInteger.compile_sound b n cap rho bound decl l v (fun _ => none) (numbers bound rho)
            lhs.inv (MixedInteger.empty_scope ..) right
          cases cmp : MixedCompare.compareRows op v.arena r q with
          | none => simp [read,allowed,left,right,cmp] at ok
          | some pair =>
            obtain ⟨last,k⟩ := pair
            simp [read,allowed,left,right,cmp] at ok
            obtain ⟨rfl,rfl⟩ := ok
            obtain ⟨wf,keep,hk⟩ := MixedCompare.shape op v.arena last k r q rhs.inv.arena cmp
            have advance : Advance v {v with arena := last} := ⟨⟨[],by simp⟩,keep⟩
            refine ⟨change_arena _ rhs.inv _ wf keep,((from_growth lhs.growth).trans
              (from_growth rhs.growth)).trans advance,hk,?_⟩
            obtain ⟨x,hx,vx⟩ := lhs.denotes
            obtain ⟨y,hy,vy⟩ := rhs.denotes
            intro tail m truth
            have sameWidth : r.length = q.length :=
              lhs.length.trans (rhs.growth.width.symm.trans rhs.length.symm)
            have result := MixedCompare.final_value op v.arena last k rhs.inv.arena
              (words v rho tail) r q sameWidth cmp m truth
            rw [vx.later rhs.growth tail,vy tail] at result
            simp only [evaluateInput,hx,hy,bind,Option.bind_some,pure,Option.some.injEq]
            cases h : m k <;> simp_all
    · simp [read,allowed] at ok

/-- Start from any valid binder/graph prefix. Both raw affine rows and every
new logical node are computed by visiting the mixed expression. -/
theorem run_sound (bound : MixedInteger.Decls) (cap : Nat) (rho : Nat → Source α)
    (decl : Declarations bound n rho) (t : Term tag) (s out : State) (i : Nat)
    (inv : Invariant n cap rho s) (ok : run bound cap t s = some (out,i)) :
    MixedLogic.Result n cap rho s out i (source bound rho t) :=
  visit_sound _ _ _ rho (comparison bound cap rho decl) _ _ t s out i inv
    ⟨by simp, by simp⟩ ok

end NativeProof.MixedScalar
